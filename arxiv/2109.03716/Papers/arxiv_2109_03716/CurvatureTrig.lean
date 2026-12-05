module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jose F. Cariñena, Manuel F. Rañada, Mariano Santander, "Superintegrability on the
   3-dimensional spaces with curvature. Oscillator-related and Kepler-related systems on the Sphere
   $S^3$ and on the Hyperbolic space $H^3$", arXiv:2109.03716,
   https://arxiv.org/abs/2109.03716. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent

/-!
# Curvature-dependent trigonometric and hyperbolic functions

Section 2 foundational properties of the curvature-dependent trigonometric/hyperbolic tangent
`Tan_κ(r) = Sin_κ(r) / Cos_κ(r)` built atop `TauCeti.curvatureSine`, `TauCeti.curvatureCosine`, and
`TauCeti.curvatureCotangent`, together with Euclidean limits (`κ → 0`) and radial asymptotics for
the curved oscillator and Kepler potentials.

## Main declarations

* `Papers.arxiv_2109_03716.curvatureTangent` and unfolding / specialization / sign / derivative
  lemmas (`curvatureTangent_def`, `curvatureTangent_of_pos`, `curvatureTangent_of_neg`,
  `curvatureTangent_pos`, `curvatureTangent_ne_zero`, `inv_curvatureTangent_eq_curvatureCotangent`,
  `one_add_mul_curvatureTangent_sq`, `hasDerivAt_curvatureTangent`, `contDiffOn_curvatureTangent`).
* Euclidean `κ → 0` limits: `tendsto_curvatureCosine_zero`, `tendsto_curvatureSine_zero`,
  `tendsto_curvatureTangent_zero`, `tendsto_curvatureCotangent_zero`.
* Hyperbolic (`κ < 0`) and spherical (`κ > 0`) asymptotics:
  `tendsto_curvatureTangent_atTop_of_neg`, `tendsto_curvatureCotangent_atTop_of_neg`,
  `tendsto_oscillatorPotential_atTop_of_neg`, `tendsto_curvatureTangent_sq_nhdsLT_of_pos`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 2 (``), Section 3.1 (spherical barrier and hyperbolic
  well limit), and Section 4.1 (Kepler asymptotics).

## Formalization Notes

Section 3.1 prose writes $1/|\kappa|$ where the hyperbolic oscillator potential limit is
$\alpha^2 / (2 |\kappa|)$ (`tendsto_oscillatorPotential_atTop_of_neg`; see
`README.md#formalization-notes`).
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Real Set
open scoped ContDiff Topology

/-- The curvature-dependent tangent function `Tan_κ(r) = Sin_κ(r) / Cos_κ(r)`. -/
def curvatureTangent (κ r : ℝ) : ℝ :=
  TauCeti.curvatureSine κ r / TauCeti.curvatureCosine κ r

/-- Unfolding formula for `curvatureTangent`. -/
theorem curvatureTangent_def (κ r : ℝ) :
    curvatureTangent κ r = TauCeti.curvatureSine κ r / TauCeti.curvatureCosine κ r := by
  rfl

@[simp, grind =]
theorem curvatureTangent_zero_left (r : ℝ) : curvatureTangent 0 r = r := by
  simp [curvatureTangent_def]

@[simp, grind =]
theorem curvatureTangent_zero_right (κ : ℝ) : curvatureTangent κ 0 = 0 := by
  simp [curvatureTangent_def]

@[simp]
theorem curvatureTangent_neg (κ r : ℝ) : curvatureTangent κ (-r) = -curvatureTangent κ r := by
  simp [curvatureTangent_def, neg_div]

/-- In positive curvature, `Tan_κ(r) = tan(√κ * r) / √κ`. -/
theorem curvatureTangent_of_pos {κ : ℝ} (hκ : 0 < κ) (r : ℝ) :
    curvatureTangent κ r = Real.tan (√κ * r) / √κ := by
  rw [curvatureTangent_def, TauCeti.curvatureSine_of_pos hκ,
    TauCeti.curvatureCosine_of_pos hκ, Real.tan_eq_sin_div_cos, div_div, div_div]
  ring

/-- In negative curvature, `Tan_κ(r) = tanh(√(-κ) * r) / √(-κ)`. -/
theorem curvatureTangent_of_neg {κ : ℝ} (hκ : κ < 0) (r : ℝ) :
    curvatureTangent κ r = Real.tanh (√(-κ) * r) / √(-κ) := by
  rw [curvatureTangent_def, TauCeti.curvatureSine_of_neg hκ,
    TauCeti.curvatureCosine_of_neg hκ, Real.tanh_eq_sinh_div_cosh, div_div, div_div]
  ring

@[simp]
theorem curvatureTangent_one (r : ℝ) : curvatureTangent 1 r = Real.tan r := by
  rw [curvatureTangent_of_pos one_pos, Real.sqrt_one, one_mul, div_one]

@[simp]
theorem curvatureTangent_neg_one (r : ℝ) : curvatureTangent (-1) r = Real.tanh r := by
  rw [curvatureTangent_of_neg (by norm_num), neg_neg, Real.sqrt_one, one_mul, div_one]

/-- Positivity of `Tan_κ(r)` on `(0, π / (2 √κ))` (for `κ > 0`) or `(0, ∞)` (for `κ ≤ 0`). -/
theorem curvatureTangent_pos {κ r : ℝ} (hr : 0 < r)
    (hbound : 0 < κ → r < Real.pi / (2 * √κ)) : 0 < curvatureTangent κ r := by
  rw [curvatureTangent_def]
  refine div_pos (TauCeti.curvatureSine_pos hr fun hκ ↦ ?_)
    (TauCeti.curvatureCosine_pos hr.le hbound)
  refine (hbound hκ).trans ?_
  rw [← div_div]
  exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hκ)).mpr (by linarith [Real.pi_pos])

/-- `Tan_κ(r)` is nonzero wherever `Sin_κ(r)` and `Cos_κ(r)` are both nonzero. -/
theorem curvatureTangent_ne_zero {κ r : ℝ} (hs : TauCeti.curvatureSine κ r ≠ 0)
    (hc : TauCeti.curvatureCosine κ r ≠ 0) : curvatureTangent κ r ≠ 0 :=
  div_ne_zero hs hc

/-- The reciprocal of `Tan_κ(r)` is `TauCeti.curvatureCotangent κ r`. -/
theorem inv_curvatureTangent_eq_curvatureCotangent (κ r : ℝ) :
    (curvatureTangent κ r)⁻¹ = TauCeti.curvatureCotangent κ r := by
  rw [curvatureTangent_def, TauCeti.curvatureCotangent_def, inv_div]

/-- Fundamental identity `1 + κ Tan_κ(r)² = 1 / Cos_κ(r)²` wherever `Cos_κ(r) ≠ 0`. -/
theorem one_add_mul_curvatureTangent_sq {κ r : ℝ} (hc : TauCeti.curvatureCosine κ r ≠ 0) :
    1 + κ * curvatureTangent κ r ^ 2 = 1 / TauCeti.curvatureCosine κ r ^ 2 := by
  have h := TauCeti.curvatureCosine_sq_add_mul_curvatureSine_sq κ r
  rw [curvatureTangent_def]
  field_simp
  linarith

/-- Positivity of `1 + κ Tan_κ(r)²` wherever `Cos_κ(r) ≠ 0`. -/
theorem one_add_mul_curvatureTangent_sq_pos {κ r : ℝ} (hc : TauCeti.curvatureCosine κ r ≠ 0) :
    0 < 1 + κ * curvatureTangent κ r ^ 2 := by
  rw [one_add_mul_curvatureTangent_sq hc]
  exact one_div_pos.mpr (sq_pos_of_ne_zero hc)

/-- Expression for `Cos_κ(r)²` in terms of `Tan_κ(r)`. -/
theorem curvatureCosine_sq_eq_inv {κ r : ℝ} (hc : TauCeti.curvatureCosine κ r ≠ 0) :
    TauCeti.curvatureCosine κ r ^ 2 = (1 + κ * curvatureTangent κ r ^ 2)⁻¹ := by
  rw [one_add_mul_curvatureTangent_sq hc, one_div, inv_inv]

/-- Expression for `Sin_κ(r)²` in terms of `Tan_κ(r)`. -/
theorem curvatureSine_sq_eq_div {κ r : ℝ} (hc : TauCeti.curvatureCosine κ r ≠ 0) :
    TauCeti.curvatureSine κ r ^ 2 =
      curvatureTangent κ r ^ 2 / (1 + κ * curvatureTangent κ r ^ 2) := by
  rw [one_add_mul_curvatureTangent_sq hc, curvatureTangent_def]
  field_simp

/-- Derivative of `Tan_κ` in reciprocal-cosine form. -/
theorem hasDerivAt_curvatureTangent {κ r : ℝ} (hc : TauCeti.curvatureCosine κ r ≠ 0) :
    HasDerivAt (curvatureTangent κ) (1 / TauCeti.curvatureCosine κ r ^ 2) r := by
  refine ((TauCeti.hasDerivAt_curvatureSine κ r).div
    (TauCeti.hasDerivAt_curvatureCosine κ r) hc).congr_deriv ?_
  have h := TauCeti.curvatureCosine_sq_add_mul_curvatureSine_sq κ r
  field_simp
  linear_combination h

/-- Derivative of `Tan_κ` in Riccati form `1 + κ Tan_κ(r)²`. -/
theorem hasDerivAt_curvatureTangent_eq_one_add {κ r : ℝ}
    (hc : TauCeti.curvatureCosine κ r ≠ 0) :
    HasDerivAt (curvatureTangent κ) (1 + κ * curvatureTangent κ r ^ 2) r :=
  (hasDerivAt_curvatureTangent hc).congr_deriv (one_add_mul_curvatureTangent_sq hc).symm

@[simp]
theorem deriv_curvatureTangent {κ r : ℝ} (hc : TauCeti.curvatureCosine κ r ≠ 0) :
    deriv (curvatureTangent κ) r = 1 / TauCeti.curvatureCosine κ r ^ 2 :=
  (hasDerivAt_curvatureTangent hc).deriv

/-- `Tan_κ` is smooth on the open locus `{r | Cos_κ(r) ≠ 0}`. -/
theorem contDiffOn_curvatureTangent (κ : ℝ) :
    ContDiffOn ℝ ∞ (curvatureTangent κ) {r | TauCeti.curvatureCosine κ r ≠ 0} :=
  (TauCeti.contDiff_curvatureSine κ).contDiffOn.div
    (TauCeti.contDiff_curvatureCosine κ).contDiffOn fun _ hr ↦ hr

private theorem tendsto_zero_of_lt_eq_gt {f : ℝ → ℝ} {L : ℝ}
    (hneg : Tendsto f (𝓝[<] 0) (𝓝 L)) (hzero : f 0 = L)
    (hpos : Tendsto f (𝓝[>] 0) (𝓝 L)) : Tendsto f (𝓝 0) (𝓝 L) := by
  rw [← nhdsWithin_univ]
  have huniv : (Set.univ : Set ℝ) = Iio 0 ∪ ({0} ∪ Ioi 0) := by
    ext x
    simp
  rw [huniv, nhdsWithin_union, nhdsWithin_union, nhdsWithin_singleton]
  have hpt : Tendsto f (pure 0) (𝓝 L) := by
    simpa [hzero] using tendsto_pure_nhds f 0
  exact hneg.sup (hpt.sup hpos)

/-- Euclidean limit `lim_{κ → 0} Cos_κ(r) = 1`. -/
theorem tendsto_curvatureCosine_zero (r : ℝ) :
    Tendsto (fun κ ↦ TauCeti.curvatureCosine κ r) (𝓝 0) (𝓝 1) := by
  refine tendsto_zero_of_lt_eq_gt ?_ (TauCeti.curvatureCosine_zero_left r) ?_
  · have hcont : Continuous fun κ : ℝ ↦ Real.cosh (√(-κ) * r) := by fun_prop
    have hlim : Tendsto (fun κ : ℝ ↦ Real.cosh (√(-κ) * r)) (𝓝[<] 0) (𝓝 1) := by
      simpa using (hcont.continuousWithinAt (s := Iio 0) (x := 0)).tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact (TauCeti.curvatureCosine_of_neg hκ r).symm
  · have hcont : Continuous fun κ : ℝ ↦ Real.cos (√κ * r) := by fun_prop
    have hlim : Tendsto (fun κ : ℝ ↦ Real.cos (√κ * r)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact (TauCeti.curvatureCosine_of_pos hκ r).symm

private theorem tendsto_sin_div_zero :
    Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
  have heq : (fun u : ℝ ↦ Real.sin u / u) = slope Real.sin 0 := by
    ext u
    simp [slope_def_field]
  simpa [heq] using (Real.hasDerivAt_sin 0).tendsto_slope

private theorem tendsto_sinh_div_zero :
    Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
  have heq : (fun u : ℝ ↦ Real.sinh u / u) = slope Real.sinh 0 := by
    ext u
    simp [slope_def_field]
  simpa [heq] using (Real.hasDerivAt_sinh 0).tendsto_slope

/-- Euclidean limit `lim_{κ → 0} Sin_κ(r) = r`. -/
theorem tendsto_curvatureSine_zero (r : ℝ) :
    Tendsto (fun κ ↦ TauCeti.curvatureSine κ r) (𝓝 0) (𝓝 r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp only [TauCeti.curvatureSine_zero_right, tendsto_const_nhds]
  refine tendsto_zero_of_lt_eq_gt ?_ (TauCeti.curvatureSine_zero_left r) ?_
  · have hg : Tendsto (fun κ : ℝ ↦ √(-κ) * r) (𝓝[<] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous fun κ : ℝ ↦ √(-κ) * r := by fun_prop
        simpa using (hcont.continuousWithinAt (s := Iio 0) (x := 0)).tendsto
      · filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ < 0)
        exact mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne' hr
    have hlim : Tendsto (fun κ : ℝ ↦ r * (Real.sinh (√(-κ) * r) / (√(-κ) * r)))
        (𝓝[<] 0) (𝓝 r) := by
      simpa using (tendsto_sinh_div_zero.comp hg).const_mul r
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ < 0)
    rw [TauCeti.curvatureSine_of_neg hκ r]
    have hs : √(-κ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
    field_simp
  · have hg : Tendsto (fun κ : ℝ ↦ √κ * r) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous fun κ : ℝ ↦ √κ * r := by fun_prop
        simpa using (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      · filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
        exact mul_ne_zero (Real.sqrt_pos.mpr hκ).ne' hr
    have hlim : Tendsto (fun κ : ℝ ↦ r * (Real.sin (√κ * r) / (√κ * r))) (𝓝[>] 0) (𝓝 r) := by
      simpa using (tendsto_sin_div_zero.comp hg).const_mul r
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
    rw [TauCeti.curvatureSine_of_pos hκ r]
    have hs : √κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    field_simp

/-- Euclidean limit `lim_{κ → 0} Tan_κ(r) = r`. -/
theorem tendsto_curvatureTangent_zero (r : ℝ) :
    Tendsto (fun κ ↦ curvatureTangent κ r) (𝓝 0) (𝓝 r) := by
  convert (tendsto_curvatureSine_zero r).div (tendsto_curvatureCosine_zero r) one_ne_zero using 1
  · ext κ
    rw [curvatureTangent_def, Pi.div_apply]
  · simp

/-- Euclidean limit `lim_{κ → 0} Cot_κ(r) = r⁻¹` for `r ≠ 0`. -/
theorem tendsto_curvatureCotangent_zero {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun κ ↦ TauCeti.curvatureCotangent κ r) (𝓝 0) (𝓝 r⁻¹) := by
  convert (tendsto_curvatureCosine_zero r).div (tendsto_curvatureSine_zero r) hr using 1
  · ext κ
    simp [TauCeti.curvatureCotangent_def]
  · simp [one_div]

private theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : Real.tanh = fun x : ℝ ↦ (1 - Real.exp (-x) ^ 2) / (1 + Real.exp (-x) ^ 2) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg x]
    have hne : Real.exp x ≠ 0 := Real.exp_ne_zero x
    field_simp
  rw [heq]
  have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-x) ^ 2) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  convert (tendsto_const_nhds (x := (1 : ℝ)).sub h0).div
    (tendsto_const_nhds (x := (1 : ℝ)).add h0) (by norm_num) using 1
  simp

/-- Hyperbolic asymptotic limit `lim_{r → ∞} Tan_κ(r) = 1 / √(-κ)` for `κ < 0`. -/
theorem tendsto_curvatureTangent_atTop_of_neg {κ : ℝ} (hκ : κ < 0) :
    Tendsto (curvatureTangent κ) atTop (𝓝 (1 / √(-κ))) := by
  have hfun : curvatureTangent κ = fun r ↦ Real.tanh (√(-κ) * r) / √(-κ) :=
    funext (curvatureTangent_of_neg hκ)
  rw [hfun]
  have hmul : Tendsto (fun r : ℝ ↦ √(-κ) * r) atTop atTop :=
    tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr (neg_pos.mpr hκ))
  exact (tendsto_tanh_atTop.comp hmul).div_const (√(-κ))

/-- Hyperbolic asymptotic limit `lim_{r → ∞} 1 / Tan_κ(r) = √(-κ)` for `κ < 0`. -/
theorem tendsto_curvatureCotangent_atTop_of_neg {κ : ℝ} (hκ : κ < 0) :
    Tendsto (TauCeti.curvatureCotangent κ) atTop (𝓝 (√(-κ))) := by
  have hne : 1 / √(-κ) ≠ 0 := one_div_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
  have hlim : Tendsto (fun r ↦ (curvatureTangent κ r)⁻¹) atTop (𝓝 ((1 / √(-κ))⁻¹)) :=
    (tendsto_curvatureTangent_atTop_of_neg hκ).inv₀ hne
  simpa only [inv_curvatureTangent_eq_curvatureCotangent, one_div, inv_inv] using hlim

/-- Hyperbolic well depth limit `lim_{r → ∞} (1 / 2) * α² * Tan_κ(r)² = α² / (2 |κ|)` for
`κ < 0`. -/
theorem tendsto_oscillatorPotential_atTop_of_neg {κ α : ℝ} (hκ : κ < 0) :
    Tendsto (fun r ↦ (1 / 2) * α ^ 2 * curvatureTangent κ r ^ 2) atTop
      (𝓝 (α ^ 2 / (2 * |κ|))) := by
  have hsq : √(-κ) ^ 2 = -κ := Real.sq_sqrt (neg_pos.mpr hκ).le
  have heq : α ^ 2 / (2 * |κ|) = (1 / 2) * α ^ 2 * (1 / √(-κ)) ^ 2 := by
    rw [abs_of_neg hκ, div_pow, one_pow, hsq]
    ring
  rw [heq]
  exact ((tendsto_curvatureTangent_atTop_of_neg hκ).pow 2).const_mul ((1 / 2) * α ^ 2)

/-- Spherical potential barrier `lim_{r → (π / (2 √κ))⁻} Tan_κ(r)² = +∞` for `κ > 0`. -/
theorem tendsto_curvatureTangent_sq_nhdsLT_of_pos {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun r ↦ curvatureTangent κ r ^ 2) (𝓝[<] (Real.pi / (2 * √κ))) atTop := by
  have hs : 0 < √κ := Real.sqrt_pos.mpr hκ
  have heq : √κ * (Real.pi / (2 * √κ)) = Real.pi / 2 := by field_simp
  have harg : Tendsto (fun r : ℝ ↦ √κ * r) (𝓝[<] (Real.pi / (2 * √κ))) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous fun r : ℝ ↦ √κ * r := by fun_prop
      rw [← heq]
      exact (hcont.continuousWithinAt (s := Iio _) (x := _)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with r (hr : r < Real.pi / (2 * √κ))
      exact (mul_lt_mul_of_pos_left hr hs).trans_eq heq
  have htan : Tendsto (fun r ↦ Real.tan (√κ * r) / √κ) (𝓝[<] (Real.pi / (2 * √κ))) atTop :=
    (Real.tendsto_tan_pi_div_two.comp harg).atTop_div_const hs
  exact ((tendsto_pow_atTop two_ne_zero).comp htan).congr fun r ↦ by
    dsimp only [Function.comp_apply]
    rw [← curvatureTangent_of_pos hκ r]

end Papers.arxiv_2109_03716
