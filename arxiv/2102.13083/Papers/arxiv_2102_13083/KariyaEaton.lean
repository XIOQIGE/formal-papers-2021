module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Probability.Distributions.Gamma
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Beta.Square
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Kariya–Eaton Two-Dimensional Risk Reduction for Spherically Symmetric Laws

For a random vector `X` on a finite-dimensional real inner product space `E` of dimension
`d ≥ 2` with spherically symmetric Lebesgue density `x ↦ f (‖x - θ‖ ^ 2)` centered at a nonzero
location parameter `θ ≠ 0` (`λ = ‖θ‖`), the Kariya–Eaton statistic
`(T, W) = (⟪θ, X⟫_ℝ / (‖θ‖ * ‖X‖), ‖X‖ ^ 2)` reduces `d`-dimensional expectations of orthogonally
equivariant functions to two-dimensional integrals over `(-1, 1) × (0, ∞)` with joint density

`ψ(t, w) = (π ^ ((d - 1) / 2) / Γ((d - 1) / 2)) * w ^ (d / 2 - 1) * (1 - t ^ 2) ^ ((d - 3) / 2)`
`          * f (w + λ ^ 2 - 2 * λ * t * √w)`.

Consequently, for any orthogonally equivariant estimator `δ(x) = h(‖x‖ ^ 2) • x` — and in
particular for Baranchik-type shrinkage estimators `δ(x) = (1 - b * s(‖x‖ ^ 2) / ‖x‖ ^ 2) • x` —
the frequentist risk under balanced loss depends on `θ` solely through `λ = ‖θ‖` and reduces to a
two-dimensional integral against `ψ`. The Section 4.3 six-dimensional Kotz density benchmark and its
dominance and minimaxity results live in `Papers.arxiv_2102_13083.KotzBenchmark` and
`Papers.arxiv_2102_13083.KotzMinimax`.

## Main declarations

* `Papers.arxiv_2102_13083.kariyaEatonMap`: the polar-cosine map
  `x ↦ (⟪θ, x⟫_ℝ / (‖θ‖ * ‖x‖), ‖x‖ ^ 2)`.
* `Papers.arxiv_2102_13083.kariyaEatonDensity`: the joint Lebesgue density `ψ(t, w)` on
  `(-1, 1) × (0, ∞)` of `(T, W)`.
* `Papers.arxiv_2102_13083.setLIntegral_Ioi_pow_comp_sq`: radial substitution `w = r ^ 2` on
  `(0, ∞)` with polynomial Jacobian `r ^ (d - 1)`.
* `Papers.arxiv_2102_13083.map_kariyaEatonMap_eq_withDensity`: pushforward of the spherically
  symmetric measure `(volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)))`
  along `kariyaEatonMap θ` equals `(volume : Measure (ℝ × ℝ)).withDensity` of `kariyaEatonDensity`.
* `Papers.arxiv_2102_13083.integrable_comp_kariyaEatonMap_iff`,
  `Papers.arxiv_2102_13083.integral_comp_kariyaEatonMap`,
  `Papers.arxiv_2102_13083.integral_comp_kariyaEatonMap_eq_integral_smul`,
  `Papers.arxiv_2102_13083.integral_comp_kariyaEatonMap_eq_integral_mul`: integrability and
  expectation transfer formulas for `Φ ∘ kariyaEatonMap θ`.
* `Papers.arxiv_2102_13083.isProbabilityMeasure_withDensity_kariyaEatonDensity`,
  `Papers.arxiv_2102_13083.integral_kariyaEatonDensity_eq_one`: unit mass of `kariyaEatonDensity`.
* `Papers.arxiv_2102_13083.norm_sq_equivariant_sub_self`,
  `Papers.arxiv_2102_13083.norm_sq_equivariant_sub_param`,
  `Papers.arxiv_2102_13083.norm_sq_baranchik_sub_self`: pointwise squared-error identities for
  orthogonally equivariant estimators `h(‖x‖ ^ 2) • x`.
* `Papers.arxiv_2102_13083.integral_additiveBalancedLoss_equivariant_eq`,
  `Papers.arxiv_2102_13083.integral_additiveBalancedLoss_equivariant_eq_of_norm_eq`:
  two-dimensional risk reduction and rotational invariance for additive balanced loss.
* `Papers.arxiv_2102_13083.integral_compositeBalancedLoss_equivariant_eq`,
  `Papers.arxiv_2102_13083.integral_compositeBalancedLoss_equivariant_eq_of_norm_eq`:
  two-dimensional risk reduction and rotational invariance for composite balanced loss.
* `Papers.arxiv_2102_13083.integral_additiveBalancedLoss_baranchik_eq`,
  `Papers.arxiv_2102_13083.integral_additiveBalancedLoss_baranchik_eq_of_norm_eq`: specializations
  to Baranchik estimators `(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x`.

## Source correspondence

* `manuscrit.tex`, Section 4.2 (``):
  `kariyaEatonMap`, `kariyaEatonDensity`, `map_kariyaEatonMap_eq_withDensity`,
  `integral_comp_kariyaEatonMap`.
* `manuscrit.tex`, Section 4.2 (``):
  `norm_sq_equivariant_sub_self`, `norm_sq_equivariant_sub_param`,
  `integral_additiveBalancedLoss_equivariant_eq`,
  `integral_additiveBalancedLoss_equivariant_eq_of_norm_eq`,
  `integral_additiveBalancedLoss_baranchik_eq`.

## Formalization notes

* None.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

/-! ### The Kariya–Eaton polar-cosine map and joint density -/

section MapBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Kariya–Eaton polar-cosine map sending `x : E` to `(⟪θ, x⟫_ℝ / (‖θ‖ * ‖x‖), ‖x‖ ^ 2)`,
whose components are the directional cosine `T` between `θ` and `x` and the squared norm
`W = ‖x‖ ^ 2`. -/
def kariyaEatonMap (θ x : E) : ℝ × ℝ :=
  (⟪θ, x⟫_ℝ / (‖θ‖ * ‖x‖), ‖x‖ ^ 2)

/-- Unfolding identity for `kariyaEatonMap`. -/
theorem kariyaEatonMap_def (θ x : E) :
    kariyaEatonMap θ x = (⟪θ, x⟫_ℝ / (‖θ‖ * ‖x‖), ‖x‖ ^ 2) := by
  rw [kariyaEatonMap]

/-- First coordinate (directional cosine `T`) of `kariyaEatonMap θ x`. -/
@[simp, grind =]
theorem kariyaEatonMap_fst (θ x : E) :
    (kariyaEatonMap θ x).1 = ⟪θ, x⟫_ℝ / (‖θ‖ * ‖x‖) := by
  rw [kariyaEatonMap]

/-- Second coordinate (squared norm `W = ‖x‖ ^ 2`) of `kariyaEatonMap θ x`. -/
@[simp, grind =]
theorem kariyaEatonMap_snd (θ x : E) :
    (kariyaEatonMap θ x).2 = ‖x‖ ^ 2 := by
  rw [kariyaEatonMap]

/-- Value of `kariyaEatonMap θ` at the origin `0`. -/
@[simp, grind =]
theorem kariyaEatonMap_zero_right (θ : E) :
    kariyaEatonMap θ 0 = (0, 0) := by
  simp [kariyaEatonMap_def]

/-- Value of `kariyaEatonMap` at zero location parameter `θ = 0`. -/
@[simp, grind =]
theorem kariyaEatonMap_zero_left (x : E) :
    kariyaEatonMap 0 x = (0, ‖x‖ ^ 2) := by
  simp [kariyaEatonMap_def]

/-- Along a positive ray `r • u` with `u` on the unit sphere, `kariyaEatonMap θ` evaluates to
`(⟪‖θ‖⁻¹ • θ, u⟫_ℝ, r ^ 2)`. -/
theorem kariyaEatonMap_smul_of_pos (θ : E) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E) 1) :
    kariyaEatonMap θ (r • (u : E)) = (⟪‖θ‖⁻¹ • θ, (u : E)⟫_ℝ, r ^ 2) := by
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hnr : ‖r • (u : E)‖ = r := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  rw [kariyaEatonMap_def, hnr, real_inner_smul_right, real_inner_smul_left]
  ext <;> dsimp
  · rw [mul_comm ‖θ‖ r, mul_div_mul_left _ _ hr.ne', div_eq_inv_mul]

/-- Polar decomposition of `‖r • u - θ‖ ^ 2` for `r > 0`, `u` on the unit sphere, and `θ ≠ 0`. -/
private theorem norm_smul_sub_sq_eq {θ : E} (hθ : θ ≠ 0) {r : ℝ} (hr : 0 < r)
    (u : sphere (0 : E) 1) :
    ‖r • (u : E) - θ‖ ^ 2 =
      r ^ 2 + ‖θ‖ ^ 2 - 2 * ‖θ‖ * ⟪‖θ‖⁻¹ • θ, (u : E)⟫_ℝ * √(r ^ 2) := by
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hnr : ‖r • (u : E)‖ = r := by
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
  have hθ_ne : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  rw [norm_sub_sq_real, hnr, real_inner_smul_left, real_inner_comm θ (u : E),
    real_inner_smul_left, Real.sqrt_sq hr.le]
  field_simp [hθ_ne]
  ring

end MapBasic

section MapMeasurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Kariya–Eaton map `x ↦ (⟪θ, x⟫_ℝ / (‖θ‖ * ‖x‖), ‖x‖ ^ 2)` is Borel measurable. -/
@[fun_prop]
theorem measurable_kariyaEatonMap (θ : E) : Measurable (kariyaEatonMap θ) := by
  rw [funext (kariyaEatonMap_def θ)]
  have hinner : Continuous fun x : E ↦ ⟪θ, x⟫_ℝ := continuous_const.inner continuous_id
  refine Measurable.prodMk ?_ (continuous_norm.measurable.pow_const 2)
  exact hinner.measurable.div (measurable_const.mul continuous_norm.measurable)

end MapMeasurable

section DensityBasic

/-- The Kariya–Eaton joint Lebesgue density `ψ(t, w)` on `(-1, 1) × (0, ∞)` of
`(T, W) = kariyaEatonMap θ X` when `X` has spherically symmetric density `x ↦ f (‖x - θ‖ ^ 2)`
on an inner product space of dimension `d` and `lam = ‖θ‖`. Outside `(-1, 1) × (0, ∞)` the
totalized density is `0`. -/
def kariyaEatonDensity (d : ℕ) (f : ℝ → ℝ) (lam t w : ℝ) : ℝ :=
  if t ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < w then
    (Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) *
      w ^ ((d : ℝ) / 2 - 1) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) *
      f (w + lam ^ 2 - 2 * lam * t * √w)
  else 0

/-- Unfolding identity for `kariyaEatonDensity`. -/
theorem kariyaEatonDensity_def (d : ℕ) (f : ℝ → ℝ) (lam t w : ℝ) :
    kariyaEatonDensity d f lam t w =
      if t ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < w then
        (Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) *
          w ^ ((d : ℝ) / 2 - 1) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) *
          f (w + lam ^ 2 - 2 * lam * t * √w)
      else 0 := by
  rw [kariyaEatonDensity]

/-- Value of `kariyaEatonDensity` on its open support region `(-1, 1) × (0, ∞)`. -/
theorem kariyaEatonDensity_of_mem (d : ℕ) (f : ℝ → ℝ) (lam : ℝ) {t w : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (hw : 0 < w) :
    kariyaEatonDensity d f lam t w =
      (Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) *
        w ^ ((d : ℝ) / 2 - 1) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) *
        f (w + lam ^ 2 - 2 * lam * t * √w) := by
  rw [kariyaEatonDensity_def, ite_eq_left ⟨ht, hw⟩]

/-- `kariyaEatonDensity` vanishes whenever `t ∉ (-1, 1)`. -/
@[simp, grind =]
theorem kariyaEatonDensity_of_notMem_Ioo (d : ℕ) (f : ℝ → ℝ) (lam : ℝ) {t : ℝ}
    (ht : t ∉ Set.Ioo (-1 : ℝ) 1) (w : ℝ) :
    kariyaEatonDensity d f lam t w = 0 := by
  rw [kariyaEatonDensity_def, ite_eq_right fun h ↦ ht h.1]

/-- `kariyaEatonDensity` vanishes whenever `w ≤ 0`. -/
@[simp, grind =]
theorem kariyaEatonDensity_of_nonpos (d : ℕ) (f : ℝ → ℝ) (lam t : ℝ) {w : ℝ} (hw : w ≤ 0) :
    kariyaEatonDensity d f lam t w = 0 := by
  rw [kariyaEatonDensity_def, ite_eq_right fun h ↦ hw.not_gt h.2]

/-- Sum-of-squares decomposition of the radial-cosine quadratic argument
`w + lam ^ 2 - 2 * lam * t * √w` for `0 ≤ w`. -/
theorem kariyaEaton_quad_eq {lam t w : ℝ} (hw : 0 ≤ w) :
    w + lam ^ 2 - 2 * lam * t * √w = (√w - lam * t) ^ 2 + lam ^ 2 * (1 - t ^ 2) := by
  have hsq : √w ^ 2 = w := Real.sq_sqrt hw
  linear_combination -hsq

/-- For `t ∈ [-1, 1]` and `0 ≤ w`, the quadratic argument `w + lam ^ 2 - 2 * lam * t * √w` is
nonnegative. -/
theorem kariyaEaton_quad_nonneg {lam t w : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hw : 0 ≤ w) :
    0 ≤ w + lam ^ 2 - 2 * lam * t * √w := by
  rw [kariyaEaton_quad_eq hw]
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  positivity

/-- In dimension `d ≥ 2`, `kariyaEatonDensity d f lam` is everywhere nonnegative whenever `f` is
nonnegative on `[0, ∞)`. -/
theorem kariyaEatonDensity_nonneg {d : ℕ} (hd : 2 ≤ d) {f : ℝ → ℝ}
    (hf_nn : ∀ u, 0 ≤ u → 0 ≤ f u) (lam t w : ℝ) :
    0 ≤ kariyaEatonDensity d f lam t w := by
  rw [kariyaEatonDensity_def]
  split_ifs with h
  · rcases h with ⟨ht, hw⟩
    have hd' : (0 : ℝ) < ((d : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hΓ : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos hd'
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hquad : 0 ≤ w + lam ^ 2 - 2 * lam * t * √w :=
      kariyaEaton_quad_nonneg ⟨ht.1.le, ht.2.le⟩ hw.le
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
      hΓ.le) (Real.rpow_nonneg hw.le _)) (Real.rpow_nonneg h1t _)) (hf_nn _ hquad)
  · exact le_rfl

/-- Joint measurability of `p ↦ kariyaEatonDensity d f lam p.1 p.2` on `ℝ × ℝ` for measurable `f`.
-/
@[fun_prop]
theorem measurable_kariyaEatonDensity_uncurry (d : ℕ) {f : ℝ → ℝ} (hf : Measurable f) (lam : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ kariyaEatonDensity d f lam p.1 p.2 := by
  unfold kariyaEatonDensity
  refine Measurable.ite (measurableSet_Ioo.preimage measurable_fst |>.inter
    (measurableSet_Ioi.preimage measurable_snd)) ?_ measurable_const
  fun_prop

/-- Under the measure weighted by `kariyaEatonDensity`, almost every pair `(t, w)` lies in
`(-1, 1) × (0, ∞)`. -/
theorem ae_kariyaEatonDensity_mem (d : ℕ) {f : ℝ → ℝ} (hf : Measurable f) (lam : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)).withDensity
      (fun p ↦ ENNReal.ofReal (kariyaEatonDensity d f lam p.1 p.2)),
      p.1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ 0 < p.2 := by
  rw [ae_withDensity_iff (measurable_kariyaEatonDensity_uncurry d hf lam).ennreal_ofReal]
  refine Filter.Eventually.of_forall fun p hp ↦ ?_
  by_contra hmem
  exact hp (by rw [kariyaEatonDensity_def, ite_eq_right hmem, ENNReal.ofReal_zero])

end DensityBasic

/-! ### Pushforward law and expectation transfer (Kariya–Eaton density theorem) -/

section Pushforward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Radial substitution `w = r ^ 2` for lower Lebesgue integrals on `(0, ∞)` with polynomial
Jacobian `r ^ (d - 1)` (`1 ≤ d`). -/
theorem setLIntegral_Ioi_pow_comp_sq {d : ℕ} (hd : 1 ≤ d) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * g (r ^ 2) =
      ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal ((1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1)) * g w := by
  let G : ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1)) * g w
  have hmap := congrArg (fun ν : Measure ℝ ↦ ν univ)
    (TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi G)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_restrict MeasurableSet.univ, univ_inter] at hmap
  rw [← hmap]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hrpow : (2 * r) * ((1 / 2 : ℝ) * (r ^ 2) ^ ((d : ℝ) / 2 - 1)) = r ^ (d - 1) := by
    have h1 : (2 * r) * ((1 / 2 : ℝ) * (r ^ 2) ^ ((d : ℝ) / 2 - 1)) =
        r ^ (1 : ℝ) * (r ^ (2 : ℝ)) ^ ((d : ℝ) / 2 - 1) := by
      rw [Real.rpow_one, Real.rpow_two]
      ring
    rw [h1, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    have hexp : 1 + 2 * ((d : ℝ) / 2 - 1) = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd]
      ring
    rw [hexp, Real.rpow_natCast]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hrpow]

/-- Normalizing-constant cancellation combining the sphere surface area
`2 * π ^ (d / 2) / Γ(d / 2)`, the radial Jacobian `1 / 2`, and the symmetric Beta projection
density `betaPDFReal a a ((t + 1) / 2) / 2 = (1 - t ^ 2) ^ (a - 1) / (2 * B(1 / 2, a))`
(via Legendre's duplication formula in `betaPDFReal_self_add_one_div_two`). -/
private theorem kariyaEaton_const_mul_betaPDFReal {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) (w : ℝ) :
    (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
        (betaPDFReal (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) ((t + 1) / 2) / 2) *
        ((1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1)) =
      (Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) - 1) / 2)) *
        w ^ ((d : ℝ) / 2 - 1) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hd_pos : 0 < (d : ℝ) / 2 := by linarith
  have hΓa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
  have hΓd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_pos).ne'
  have hsqrt_pi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hbeta_eq : beta (1 / 2) a = √Real.pi * Real.Gamma a / Real.Gamma ((d : ℝ) / 2) := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
    congr 2
    dsimp [a]
    ring
  have hpi : Real.pi ^ ((d : ℝ) / 2) / √Real.pi = Real.pi ^ a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub Real.pi_pos]
    congr 1
    dsimp [a]
    ring
  have hexp : a - 1 = ((d : ℝ) - 3) / 2 := by dsimp [a]; ring
  change (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
      (betaPDFReal a a ((t + 1) / 2) / 2) * ((1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1)) =
    (Real.pi ^ a / Real.Gamma a) * w ^ ((d : ℝ) / 2 - 1) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)
  rw [TauCeti.Probability.betaPDFReal_self_add_one_div_two a ht, hexp, hbeta_eq, ← hpi]
  field_simp [hΓa, hΓd, hsqrt_pi]

/-- Pushing the spherically symmetric density measure
`((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)))` forward along
`kariyaEatonMap θ` on a real inner product space of dimension `d ≥ 2` with `θ ≠ 0` yields the
measure on `ℝ × ℝ` with Lebesgue density `kariyaEatonDensity d f ‖θ‖`. -/
theorem map_kariyaEatonMap_eq_withDensity (hd : 2 ≤ Module.finrank ℝ E) {θ : E} (hθ : θ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))).map
        (kariyaEatonMap θ) =
      (volume : Measure (ℝ × ℝ)).withDensity fun p ↦
        ENNReal.ofReal (kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2) := by
  set d := Module.finrank ℝ E
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (lt_of_lt_of_le zero_lt_two hd)
  have hmap : Measurable (kariyaEatonMap θ) := measurable_kariyaEatonMap θ
  let v : E := ‖θ‖⁻¹ • θ
  have hθ_ne : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hθ_ne]
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha_pos : 0 < a := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [a]; linarith
  -- Law of the inner product `u ↦ ⟪v, u⟫_ℝ` under `uniformSphereMeasure E`.
  have hproj : (TauCeti.Probability.uniformSphereMeasure E).map
      (fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ) =
      (volume : Measure ℝ).withDensity
        (fun t ↦ ENNReal.ofReal (betaPDFReal a a ((t + 1) / 2) / 2)) := by
    rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd v, hv_norm]
    simp only [one_mul, a, d]
    rw [betaMeasure, TauCeti.Probability.map_affine_withDensity_volume _ (by norm_num)]
    refine withDensity_congr_ae (.of_forall fun t ↦ ?_)
    rw [TauCeti.Probability.affineDensity_apply, betaPDF, sub_neg_eq_add,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  -- Express `(volume : Measure E).toSphere` via `uniformSphereMeasure E` and total sphere area.
  let Sd : ℝ := 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)
  have hSd_pos : 0 < Sd := by
    have : 0 < (d : ℝ) / 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hΓ : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos this
    positivity
  have htoSphere : (volume : Measure E).toSphere =
      ENNReal.ofReal Sd • TauCeti.Probability.uniformSphereMeasure E := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul, TauCeti.toSphere_volume_apply_univ,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hSd_pos).ne' ENNReal.ofReal_ne_top, one_smul]
  ext s hs
  set H : ℝ × ℝ → ℝ≥0∞ :=
    s.indicator fun p ↦ ENNReal.ofReal (f (p.2 + ‖θ‖ ^ 2 - 2 * ‖θ‖ * p.1 * √p.2)) with hH_def
  have hH_meas : Measurable H := by
    rw [hH_def]
    refine Measurable.indicator ?_ hs
    fun_prop
  -- Step 1: Rewrite LHS in polar coordinates and substitute `w = r ^ 2`.
  have hLHS_polar :
      (((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))).map
        (kariyaEatonMap θ)) s =
      ∫⁻ u : sphere (0 : E) 1,
        (∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal ((1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1)) * H (⟪v, (u : E)⟫_ℝ, w))
        ∂(volume : Measure E).toSphere := by
    have hpre : MeasurableSet (kariyaEatonMap θ ⁻¹' s) := hmap hs
    have hF_meas : Measurable ((kariyaEatonMap θ ⁻¹' s).indicator
        fun x : E ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) := by
      refine Measurable.indicator ?_ hpre
      exact (hf.comp ((continuous_id.sub continuous_const).norm.pow 2).measurable).ennreal_ofReal
    rw [Measure.map_apply hmap hs, withDensity_apply _ hpre, ← lintegral_indicator hpre,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hF_meas]
    refine lintegral_congr fun u ↦ ?_
    calc
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) *
          (kariyaEatonMap θ ⁻¹' s).indicator
            (fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) (r • (u : E))
        = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1)) * H (⟪v, (u : E)⟫_ℝ, r ^ 2) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
          congr 1
          have hmem : r • (u : E) ∈ kariyaEatonMap θ ⁻¹' s ↔ (⟪v, (u : E)⟫_ℝ, r ^ 2) ∈ s := by
            rw [mem_preimage, kariyaEatonMap_smul_of_pos θ hr u]
          by_cases hru : (⟪v, (u : E)⟫_ℝ, r ^ 2) ∈ s
          · rw [indicator_of_mem (hmem.mpr hru), hH_def, indicator_of_mem hru,
              norm_smul_sub_sq_eq hθ hr u]
          · rw [indicator_of_notMem (hmem.not.mpr hru), hH_def, indicator_of_notMem hru]
      _ = ∫⁻ w in Ioi (0 : ℝ),
            ENNReal.ofReal ((1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1)) * H (⟪v, (u : E)⟫_ℝ, w) :=
          setLIntegral_Ioi_pow_comp_sq hd1 (fun w ↦ H (⟪v, (u : E)⟫_ℝ, w))
  -- Step 2: Push the sphere integral forward to `t ∈ ℝ` via `hproj`.
  set G_prod : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    (Ioi (0 : ℝ)).indicator
      (fun w ↦ ENNReal.ofReal ((1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1)) * H (p.1, w)) p.2 with hG_def
  have hG_meas : Measurable G_prod := by
    rw [hG_def]
    have h_ind : G_prod = (univ ×ˢ Ioi (0 : ℝ)).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * p.2 ^ ((d : ℝ) / 2 - 1)) * H p) := by
      ext ⟨t, w⟩
      by_cases hw : w ∈ Ioi (0 : ℝ) <;> simp [hG_def, hw]
    rw [← hG_def, h_ind]
    refine Measurable.indicator ?_ (MeasurableSet.univ.prod measurableSet_Ioi)
    exact ((measurable_const.mul (measurable_snd.pow_const _)).ennreal_ofReal).mul hH_meas
  set Ψ : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ w : ℝ, G_prod (t, w) with hΨ_def
  have hΨ_meas : Measurable Ψ := by
    rw [hΨ_def]
    exact hG_meas.lintegral_prod_right'
  rw [hLHS_polar]
  have hΨ_eq : ∀ u : sphere (0 : E) 1,
      (∫⁻ w in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 / 2 : ℝ) * w ^ ((d : ℝ) / 2 - 1)) * H (⟪v, (u : E)⟫_ℝ, w)) =
      Ψ ⟪v, (u : E)⟫_ℝ := fun u ↦ by
    rw [hΨ_def, ← lintegral_indicator measurableSet_Ioi, hG_def]
  simp_rw [hΨ_eq]
  rw [htoSphere, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_map hΨ_meas (by fun_prop : Measurable fun u : sphere (0 : E) 1 ↦ ⟪v, (u : E)⟫_ℝ),
    hproj,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hΨ_meas,
    ← lintegral_const_mul _ (Measurable.mul (by fun_prop) hΨ_meas)]
  -- Step 3: Rewrite RHS via Tonelli on `ℝ × ℝ` and match integrands pointwise.
  rw [withDensity_apply _ hs, ← lintegral_indicator hs, Measure.volume_eq_prod,
    lintegral_prod _ ((measurable_kariyaEatonDensity_uncurry d hf ‖θ‖).ennreal_ofReal.indicator
      hs).aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  rw [hΨ_def]
  dsimp only [Pi.mul_apply]
  rw [← mul_assoc, ← lintegral_const_mul _ (by fun_prop : Measurable fun w : ℝ ↦ G_prod (t, w))]
  refine lintegral_congr fun w ↦ ?_
  rw [hG_def]
  dsimp only
  by_cases htw : (t, w) ∈ s
  · rw [indicator_of_mem htw]
    dsimp only
    by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
    · by_cases hw : 0 < w
      · rw [indicator_of_mem (mem_Ioi.mpr hw), hH_def, indicator_of_mem htw,
          kariyaEatonDensity_of_mem d f ‖θ‖ ht hw]
        have hbeta_nn : 0 ≤ betaPDFReal a a ((t + 1) / 2) / 2 := by
          rw [TauCeti.Probability.betaPDFReal_self_add_one_div_two a ht]
          have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
          have hb : 0 < beta (1 / 2) a := beta_pos (by norm_num) ha_pos
          positivity
        rw [← ENNReal.ofReal_mul hSd_pos.le, ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg hSd_pos.le hbeta_nn),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hSd_pos.le hbeta_nn)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hw.le _))),
          kariyaEaton_const_mul_betaPDFReal hd ht w]
      · have hw_le : w ≤ 0 := not_lt.mp hw
        rw [indicator_of_notMem (mem_Ioi.not.mpr hw), mul_zero,
          kariyaEatonDensity_of_nonpos d f ‖θ‖ t hw_le, ENNReal.ofReal_zero]
    · have hnot : ¬ (0 < (t + 1) / 2 ∧ (t + 1) / 2 < 1) := by
        rintro ⟨h1, h2⟩
        exact ht ⟨by linarith, by linarith⟩
      rw [betaPDFReal, ite_eq_right hnot, zero_div, ENNReal.ofReal_zero, mul_zero, zero_mul,
        kariyaEatonDensity_of_notMem_Ioo d f ‖θ‖ ht w, ENNReal.ofReal_zero]
  · rw [indicator_of_notMem htw]
    by_cases hw : 0 < w
    · rw [indicator_of_mem (mem_Ioi.mpr hw), hH_def, indicator_of_notMem htw, mul_zero, mul_zero]
    · rw [indicator_of_notMem (mem_Ioi.not.mpr hw), mul_zero]

end Pushforward

section Integrable

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- Under a spherically symmetric density `f (‖x - θ‖ ^ 2)` on `E` (`2 ≤ dim E`, `θ ≠ 0`),
`Φ ∘ kariyaEatonMap θ` is integrable if and only if `Φ` is integrable with respect to the
two-dimensional Kariya–Eaton density measure. -/
theorem integrable_comp_kariyaEatonMap_iff (hd : 2 ≤ Module.finrank ℝ E) {θ : E} (hθ : θ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) {Φ : ℝ × ℝ → F} (hΦ : Measurable Φ) :
    Integrable (fun x ↦ Φ (kariyaEatonMap θ x))
        ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) ↔
      Integrable Φ ((volume : Measure (ℝ × ℝ)).withDensity fun p ↦
        ENNReal.ofReal (kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2)) := by
  rw [← map_kariyaEatonMap_eq_withDensity hd hθ hf,
    integrable_map_measure hΦ.aestronglyMeasurable (measurable_kariyaEatonMap θ).aemeasurable]
  rfl

end Integrable

section Expectation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

/-- Expectation reduction along `kariyaEatonMap θ`: integrating `Φ (kariyaEatonMap θ x)` on `E`
(`2 ≤ dim E`, `θ ≠ 0`) against the spherically symmetric density `f (‖x - θ‖ ^ 2)` equals
integrating `Φ` on `ℝ × ℝ` against the Kariya–Eaton density. -/
theorem integral_comp_kariyaEatonMap (hd : 2 ≤ Module.finrank ℝ E) {θ : E} (hθ : θ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) {Φ : ℝ × ℝ → F} (hΦ : Measurable Φ) :
    ∫ x, Φ (kariyaEatonMap θ x)
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) =
      ∫ p, Φ p ∂((volume : Measure (ℝ × ℝ)).withDensity fun p ↦
        ENNReal.ofReal (kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2)) := by
  rw [← map_kariyaEatonMap_eq_withDensity hd hθ hf,
    integral_map (measurable_kariyaEatonMap θ).aemeasurable hΦ.aestronglyMeasurable]

/-- Lebesgue-integral form of `integral_comp_kariyaEatonMap` when `f` is nonnegative on `[0, ∞)`:
the expectation equals the Bochner integral on `ℝ × ℝ` weighted directly by `kariyaEatonDensity`.
-/
theorem integral_comp_kariyaEatonMap_eq_integral_smul (hd : 2 ≤ Module.finrank ℝ E) {θ : E}
    (hθ : θ ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ u, 0 ≤ u → 0 ≤ f u)
    {Φ : ℝ × ℝ → F} (hΦ : Measurable Φ) :
    ∫ x, Φ (kariyaEatonMap θ x)
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) =
      ∫ p : ℝ × ℝ, kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2 • Φ p := by
  rw [integral_comp_kariyaEatonMap hd hθ hf hΦ,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_kariyaEatonDensity_uncurry _ hf ‖θ‖).aemeasurable
      (Filter.Eventually.of_forall fun p ↦ kariyaEatonDensity_nonneg hd hf_nn ‖θ‖ p.1 p.2)]

/-- Scalar Lebesgue-integral form of `integral_comp_kariyaEatonMap` when `f` is nonnegative on
`[0, ∞)`. -/
theorem integral_comp_kariyaEatonMap_eq_integral_mul (hd : 2 ≤ Module.finrank ℝ E) {θ : E}
    (hθ : θ ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ u, 0 ≤ u → 0 ≤ f u)
    {Φ : ℝ × ℝ → ℝ} (hΦ : Measurable Φ) :
    ∫ x, Φ (kariyaEatonMap θ x)
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) =
      ∫ p : ℝ × ℝ, kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2 * Φ p := by
  simpa only [smul_eq_mul] using integral_comp_kariyaEatonMap_eq_integral_smul hd hθ hf hf_nn hΦ

/-- If `x ↦ f (‖x - θ‖ ^ 2)` defines a probability measure on `E` (`2 ≤ dim E`, `θ ≠ 0`), then
`kariyaEatonDensity` defines a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_withDensity_kariyaEatonDensity (hd : 2 ≤ Module.finrank ℝ E)
    {θ : E} (hθ : θ ≠ 0) {f : ℝ → ℝ} (hf : Measurable f)
    [IsProbabilityMeasure ((volume : Measure E).withDensity
      fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)))] :
    IsProbabilityMeasure ((volume : Measure (ℝ × ℝ)).withDensity fun p ↦
      ENNReal.ofReal (kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2)) := by
  rw [← map_kariyaEatonMap_eq_withDensity hd hθ hf]
  infer_instance

/-- If `x ↦ f (‖x - θ‖ ^ 2)` defines a probability measure on `E` (`2 ≤ dim E`, `θ ≠ 0`) and `f`
is nonnegative on `[0, ∞)`, then `kariyaEatonDensity` integrates to `1` over `ℝ × ℝ`. -/
theorem integral_kariyaEatonDensity_eq_one (hd : 2 ≤ Module.finrank ℝ E) {θ : E} (hθ : θ ≠ 0)
    {f : ℝ → ℝ} (hf : Measurable f) (hf_nn : ∀ u, 0 ≤ u → 0 ≤ f u)
    [IsProbabilityMeasure ((volume : Measure E).withDensity
      fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)))] :
    ∫ p : ℝ × ℝ, kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2 = 1 := by
  have h := integral_comp_kariyaEatonMap_eq_integral_mul hd hθ hf hf_nn
    (Φ := fun _ ↦ (1 : ℝ)) measurable_const
  simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul] using h.symm

end Expectation

/-! ### Two-dimensional risk reduction for orthogonally equivariant estimators -/

section PointwiseLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise goodness-of-fit squared error for an orthogonally equivariant estimator
`δ(x) = h(‖x‖ ^ 2) • x` relative to the benchmark estimator `x`. -/
theorem norm_sq_equivariant_sub_self (h : ℝ → ℝ) (x : E) :
    ‖h (‖x‖ ^ 2) • x - x‖ ^ 2 = (h (‖x‖ ^ 2) - 1) ^ 2 * ‖x‖ ^ 2 := by
  have hsub : h (‖x‖ ^ 2) • x - x = (h (‖x‖ ^ 2) - 1) • x := by
    rw [sub_smul, one_smul]
  rw [hsub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Pointwise estimation squared error for an orthogonally equivariant estimator
`δ(x) = h(‖x‖ ^ 2) • x` relative to `θ`, expressed in terms of `‖θ‖` and the Kariya–Eaton
coordinates `(T, W) = (⟪θ, x⟫_ℝ / (‖θ‖ * ‖x‖), ‖x‖ ^ 2)`. The identity holds unconditionally for
all `θ, x : E`, including `x = 0` and `θ = 0`. -/
theorem norm_sq_equivariant_sub_param (h : ℝ → ℝ) (θ x : E) :
    ‖h (‖x‖ ^ 2) • x - θ‖ ^ 2 =
      ‖θ‖ ^ 2 + (h (‖x‖ ^ 2)) ^ 2 * ‖x‖ ^ 2 -
        2 * ‖θ‖ * (⟪θ, x⟫_ℝ / (‖θ‖ * ‖x‖)) * √(‖x‖ ^ 2) * h (‖x‖ ^ 2) := by
  have hx_sqrt : √(‖x‖ ^ 2) = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_comm x θ, hx_sqrt]
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hθ_ne : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
      have hx_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      field_simp [hθ_ne, hx_ne]
      ring

/-- Pointwise goodness-of-fit squared error for a Baranchik-type estimator
`(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x` relative to `x`. -/
theorem norm_sq_baranchik_sub_self (b : ℝ) (s : ℝ → ℝ) (x : E) :
    ‖(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x - x‖ ^ 2 =
      b ^ 2 * s (‖x‖ ^ 2) ^ 2 / ‖x‖ ^ 2 := by
  rw [norm_sq_equivariant_sub_self (fun w ↦ 1 - b * (s w / w)) x]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hw : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    field_simp [hw]
    ring

end PointwiseLoss

section RiskReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Two-dimensional frequentist risk reduction for additive balanced loss.**
For `2 ≤ dim E`, `θ ≠ 0`, spherically symmetric model density `x ↦ f (‖x - θ‖ ^ 2)`, and any
measurable loss profile `ρ` and equivariant multiplier `h` whose two balanced-loss components are
integrable, the `d`-dimensional frequentist risk of `δ(x) = h(‖x‖ ^ 2) • x` equals the weighted
sum of two-dimensional expectations under `kariyaEatonDensity`. -/
theorem integral_additiveBalancedLoss_equivariant_eq (hd : 2 ≤ Module.finrank ℝ E)
    {θ : E} (hθ : θ ≠ 0) {f ρ h : ℝ → ℝ} (hf : Measurable f) (hρ : Measurable ρ)
    (hh : Measurable h) (ω : ℝ)
    (hInt₁ : Integrable (fun x : E ↦ ρ (‖h (‖x‖ ^ 2) • x - x‖ ^ 2))
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))))
    (hInt₂ : Integrable (fun x : E ↦ ρ (‖h (‖x‖ ^ 2) • x - θ‖ ^ 2))
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)))) :
    ∫ x, (ω * ρ (‖h (‖x‖ ^ 2) • x - x‖ ^ 2) + (1 - ω) * ρ (‖h (‖x‖ ^ 2) • x - θ‖ ^ 2))
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) =
      ω * ∫ p, ρ ((h p.2 - 1) ^ 2 * p.2)
          ∂((volume : Measure (ℝ × ℝ)).withDensity fun p ↦
            ENNReal.ofReal (kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2)) +
        (1 - ω) * ∫ p, ρ (‖θ‖ ^ 2 + (h p.2) ^ 2 * p.2 - 2 * ‖θ‖ * p.1 * √p.2 * h p.2)
          ∂((volume : Measure (ℝ × ℝ)).withDensity fun p ↦
            ENNReal.ofReal (kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2)) := by
  rw [integral_add (hInt₁.const_mul ω) (hInt₂.const_mul (1 - ω)),
    integral_const_mul, integral_const_mul]
  have hterm₁ : (fun x : E ↦ ρ (‖h (‖x‖ ^ 2) • x - x‖ ^ 2)) =
      fun x : E ↦ (fun p : ℝ × ℝ ↦ ρ ((h p.2 - 1) ^ 2 * p.2)) (kariyaEatonMap θ x) := by
    ext x
    simp only [norm_sq_equivariant_sub_self, kariyaEatonMap_snd]
  have hterm₂ : (fun x : E ↦ ρ (‖h (‖x‖ ^ 2) • x - θ‖ ^ 2)) =
      fun x : E ↦ (fun p : ℝ × ℝ ↦
        ρ (‖θ‖ ^ 2 + (h p.2) ^ 2 * p.2 - 2 * ‖θ‖ * p.1 * √p.2 * h p.2))
        (kariyaEatonMap θ x) := by
    ext x
    simp only [norm_sq_equivariant_sub_param, kariyaEatonMap_fst, kariyaEatonMap_snd]
  rw [hterm₁, hterm₂,
    integral_comp_kariyaEatonMap hd hθ hf
      (Φ := fun p : ℝ × ℝ ↦ ρ ((h p.2 - 1) ^ 2 * p.2)) (by fun_prop),
    integral_comp_kariyaEatonMap hd hθ hf
      (Φ := fun p : ℝ × ℝ ↦ ρ (‖θ‖ ^ 2 + (h p.2) ^ 2 * p.2 - 2 * ‖θ‖ * p.1 * √p.2 * h p.2))
      (by fun_prop)]

/-- **Rotational invariance of additive balanced frequentist risk.**
For an orthogonally equivariant estimator `δ(x) = h(‖x‖ ^ 2) • x` in dimension `d ≥ 2`, the
frequentist risk under additive balanced loss depends on `θ` solely through `‖θ‖`: whenever
`‖θ₁‖ = ‖θ₂‖`, the risks at `θ₁` and `θ₂` coincide. -/
theorem integral_additiveBalancedLoss_equivariant_eq_of_norm_eq (hd : 2 ≤ Module.finrank ℝ E)
    {θ₁ θ₂ : E} (hnorm : ‖θ₁‖ = ‖θ₂‖) {f ρ h : ℝ → ℝ} (hf : Measurable f)
    (hρ : Measurable ρ) (hh : Measurable h) (ω : ℝ) :
    ∫ x, (ω * ρ (‖h (‖x‖ ^ 2) • x - x‖ ^ 2) + (1 - ω) * ρ (‖h (‖x‖ ^ 2) • x - θ₁‖ ^ 2))
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ₁‖ ^ 2))) =
      ∫ x, (ω * ρ (‖h (‖x‖ ^ 2) • x - x‖ ^ 2) + (1 - ω) * ρ (‖h (‖x‖ ^ 2) • x - θ₂‖ ^ 2))
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ₂‖ ^ 2))) := by
  rcases eq_or_ne θ₁ 0 with rfl | hθ₁
  · have hθ₂ : θ₂ = 0 := norm_eq_zero.mp (by simpa using hnorm.symm)
    subst hθ₂
    rfl
  · have hθ₂ : θ₂ ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr hθ₁)
    let Φ : ℝ → ℝ × ℝ → ℝ := fun lam p ↦
      ω * ρ ((h p.2 - 1) ^ 2 * p.2) +
        (1 - ω) * ρ (lam ^ 2 + (h p.2) ^ 2 * p.2 - 2 * lam * p.1 * √p.2 * h p.2)
    have hΦ : ∀ lam, Measurable (Φ lam) := fun lam ↦ by
      unfold Φ
      fun_prop
    have heq : ∀ θ : E,
        (fun x : E ↦ ω * ρ (‖h (‖x‖ ^ 2) • x - x‖ ^ 2) +
          (1 - ω) * ρ (‖h (‖x‖ ^ 2) • x - θ‖ ^ 2)) =
        fun x : E ↦ Φ ‖θ‖ (kariyaEatonMap θ x) := fun θ ↦ by
      ext x
      simp only [Φ, norm_sq_equivariant_sub_self, norm_sq_equivariant_sub_param,
        kariyaEatonMap_fst, kariyaEatonMap_snd]
    rw [heq θ₁, heq θ₂, integral_comp_kariyaEatonMap hd hθ₁ hf (hΦ ‖θ₁‖),
      integral_comp_kariyaEatonMap hd hθ₂ hf (hΦ ‖θ₂‖), hnorm]

/-- **Two-dimensional frequentist risk reduction for composite balanced loss.**
For `2 ≤ dim E` and `θ ≠ 0`, the frequentist risk of `δ(x) = h(‖x‖ ^ 2) • x` under the composite
balanced loss `ℓ(ω ‖δ(x) - x‖ ^ 2 + (1 - ω) ‖δ(x) - θ‖ ^ 2)` equals the two-dimensional
expectation against `kariyaEatonDensity`. -/
theorem integral_compositeBalancedLoss_equivariant_eq (hd : 2 ≤ Module.finrank ℝ E)
    {θ : E} (hθ : θ ≠ 0) {f ℓ h : ℝ → ℝ} (hf : Measurable f) (hℓ : Measurable ℓ)
    (hh : Measurable h) (ω : ℝ) :
    ∫ x, ℓ (ω * ‖h (‖x‖ ^ 2) • x - x‖ ^ 2 + (1 - ω) * ‖h (‖x‖ ^ 2) • x - θ‖ ^ 2)
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) =
      ∫ p, ℓ (ω * ((h p.2 - 1) ^ 2 * p.2) +
          (1 - ω) * (‖θ‖ ^ 2 + (h p.2) ^ 2 * p.2 - 2 * ‖θ‖ * p.1 * √p.2 * h p.2))
        ∂((volume : Measure (ℝ × ℝ)).withDensity fun p ↦
          ENNReal.ofReal (kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2)) := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    ℓ (ω * ((h p.2 - 1) ^ 2 * p.2) +
      (1 - ω) * (‖θ‖ ^ 2 + (h p.2) ^ 2 * p.2 - 2 * ‖θ‖ * p.1 * √p.2 * h p.2))
  have hΦ : Measurable Φ := by
    unfold Φ
    fun_prop
  have heq : (fun x : E ↦
      ℓ (ω * ‖h (‖x‖ ^ 2) • x - x‖ ^ 2 + (1 - ω) * ‖h (‖x‖ ^ 2) • x - θ‖ ^ 2)) =
      fun x : E ↦ Φ (kariyaEatonMap θ x) := by
    ext x
    simp only [Φ, norm_sq_equivariant_sub_self, norm_sq_equivariant_sub_param,
      kariyaEatonMap_fst, kariyaEatonMap_snd]
  rw [heq, integral_comp_kariyaEatonMap hd hθ hf hΦ]

/-- **Rotational invariance of composite balanced frequentist risk.**
Whenever `‖θ₁‖ = ‖θ₂‖` in dimension `d ≥ 2`, the composite balanced frequentist risks of
`δ(x) = h(‖x‖ ^ 2) • x` at `θ₁` and `θ₂` coincide. -/
theorem integral_compositeBalancedLoss_equivariant_eq_of_norm_eq (hd : 2 ≤ Module.finrank ℝ E)
    {θ₁ θ₂ : E} (hnorm : ‖θ₁‖ = ‖θ₂‖) {f ℓ h : ℝ → ℝ} (hf : Measurable f)
    (hℓ : Measurable ℓ) (hh : Measurable h) (ω : ℝ) :
    ∫ x, ℓ (ω * ‖h (‖x‖ ^ 2) • x - x‖ ^ 2 + (1 - ω) * ‖h (‖x‖ ^ 2) • x - θ₁‖ ^ 2)
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ₁‖ ^ 2))) =
      ∫ x, ℓ (ω * ‖h (‖x‖ ^ 2) • x - x‖ ^ 2 + (1 - ω) * ‖h (‖x‖ ^ 2) • x - θ₂‖ ^ 2)
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ₂‖ ^ 2))) := by
  rcases eq_or_ne θ₁ 0 with rfl | hθ₁
  · have hθ₂ : θ₂ = 0 := norm_eq_zero.mp (by simpa using hnorm.symm)
    subst hθ₂
    rfl
  · have hθ₂ : θ₂ ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr hθ₁)
    rw [integral_compositeBalancedLoss_equivariant_eq hd hθ₁ hf hℓ hh ω,
      integral_compositeBalancedLoss_equivariant_eq hd hθ₂ hf hℓ hh ω, hnorm]

/-- **Two-dimensional frequentist risk reduction for Baranchik-type shrinkage estimators.**
Specializing `integral_additiveBalancedLoss_equivariant_eq` to the Baranchik multiplier
`h(w) = 1 - b * (s(w) / w)` reduces the frequentist risk of
`δ(x) = (1 - b * (s(‖x‖ ^ 2) / ‖x‖ ^ 2)) • x` to a two-dimensional integral against
`kariyaEatonDensity`, with goodness-of-fit integrand `ρ (b ^ 2 * s(w) ^ 2 / w)`. -/
theorem integral_additiveBalancedLoss_baranchik_eq (hd : 2 ≤ Module.finrank ℝ E)
    {θ : E} (hθ : θ ≠ 0) {f ρ s : ℝ → ℝ} (hf : Measurable f) (hρ : Measurable ρ)
    (hs : Measurable s) (ω b : ℝ)
    (hInt₁ : Integrable (fun x : E ↦ ρ (‖(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x - x‖ ^ 2))
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))))
    (hInt₂ : Integrable (fun x : E ↦ ρ (‖(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x - θ‖ ^ 2))
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)))) :
    ∫ x, (ω * ρ (‖(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x - x‖ ^ 2) +
          (1 - ω) * ρ (‖(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x - θ‖ ^ 2))
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) =
      ω * ∫ p, ρ (b ^ 2 * s p.2 ^ 2 / p.2)
          ∂((volume : Measure (ℝ × ℝ)).withDensity fun p ↦
            ENNReal.ofReal (kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2)) +
        (1 - ω) * ∫ p,
          ρ (‖θ‖ ^ 2 + (1 - b * (s p.2 / p.2)) ^ 2 * p.2 -
            2 * ‖θ‖ * p.1 * √p.2 * (1 - b * (s p.2 / p.2)))
          ∂((volume : Measure (ℝ × ℝ)).withDensity fun p ↦
            ENNReal.ofReal (kariyaEatonDensity (Module.finrank ℝ E) f ‖θ‖ p.1 p.2)) := by
  have hh : Measurable fun w : ℝ ↦ 1 - b * (s w / w) := by fun_prop
  rw [integral_additiveBalancedLoss_equivariant_eq hd hθ hf hρ hh ω hInt₁ hInt₂]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [ae_kariyaEatonDensity_mem (Module.finrank ℝ E) hf ‖θ‖] with p hp
  congr 1
  have hw : p.2 ≠ 0 := hp.2.ne'
  field_simp [hw]
  ring

/-- **Rotational invariance of Baranchik frequentist risk.**
For a Baranchik-type estimator `δ(x) = (1 - b * (s(‖x‖ ^ 2) / ‖x‖ ^ 2)) • x` in dimension
`d ≥ 2`, the additive balanced frequentist risk depends on `θ` solely through `‖θ‖`. -/
theorem integral_additiveBalancedLoss_baranchik_eq_of_norm_eq (hd : 2 ≤ Module.finrank ℝ E)
    {θ₁ θ₂ : E} (hnorm : ‖θ₁‖ = ‖θ₂‖) {f ρ s : ℝ → ℝ} (hf : Measurable f)
    (hρ : Measurable ρ) (hs : Measurable s) (ω b : ℝ) :
    ∫ x, (ω * ρ (‖(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x - x‖ ^ 2) +
          (1 - ω) * ρ (‖(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x - θ₁‖ ^ 2))
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ₁‖ ^ 2))) =
      ∫ x, (ω * ρ (‖(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x - x‖ ^ 2) +
          (1 - ω) * ρ (‖(1 - b * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)) • x - θ₂‖ ^ 2))
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ₂‖ ^ 2))) := by
  have hh : Measurable fun w : ℝ ↦ 1 - b * (s w / w) := by fun_prop
  exact integral_additiveBalancedLoss_equivariant_eq_of_norm_eq hd hnorm hf hρ hh ω

end RiskReduction

end Papers.arxiv_2102_13083
