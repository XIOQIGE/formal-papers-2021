module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_05073.ClusterFunctions
public import Papers.arxiv_2104_05073.StripGeometry
public import Papers.arxiv_2104_05073.StripKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Coordinate Propagator Rescaling and Horizontal Partial Derivatives

This module formalizes the unrescaled strip coordinate propagator and its small-rapidity scaling
limit to the spectral kernel, Gaussian tail domination of joint passage probabilities, the orthant
passage-probability integral representation, and single-coordinate as well as full mixed horizontal
partial derivative identities for strip cluster and residual functions from Alessio Squarcini,
*"Multipoint correlation functions at phase separation. Exact results from field theory"*,
`arXiv:2104.05073v1`, under standard Lean axioms.

## Main declarations

* **Coordinate propagator and small-rapidity scaling**: `yAug`, `coordPropagatorU`,
  `tendsto_exp_mul_coordPropagatorU`.
* **Orthant integral and Gaussian domination**: `gaussianCDF_chi_eq_integral_passageProb`,
  `stripClusterFun_eq_orthant_integral_add_residual`, `continuous_passageProb_x`,
  `exists_gaussian_bound_passageProb`.
* **Mixed and single-coordinate horizontal partial derivatives**: `mixedPartialX`,
  `mixedPartialX_of_coord_indep`, `mixedPartialX_gaussianCDF_chi`, `mixedPartialX_stripClusterFun`,
  `mixedPartialX_stripResidualFun`, `hasDerivAt_orthantWeight_updateX`,
  `hasDerivAt_stripClusterFun_updateX`, `deriv_stripClusterFun_updateX`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  Sec. 2 (`(12)`), Sec. 2.1 (`(06012021_1029)`, `(27052020_06)`, `(06012021_1010)`), Sec. 2.2
  (`thm_cluster_functions`), and Sec. 3.1–3.3 (single-coordinate horizontal derivatives of
  `stripClusterFun` and orthant weights).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology intervalIntegral

namespace Papers.arxiv_2104_05073

/-! ### 1. Unrescaled Coordinate Propagator and Small-Rapidity Rescaling -/

/-- Augmented vertical coordinate sequence `(R / 2, y 0, ..., y (n - 1), -R / 2)` on
`Fin (n + 2)`. -/
def yAug {n : ℕ} (R : ℝ) (y : Fin n → ℝ) (k : Fin (n + 2)) : ℝ :=
  if _ : k.val = 0 then R / 2
  else if _ : k.val = n + 1 then -R / 2
  else y ⟨k.val - 1, by omega⟩

/-- Definitional unfolding of `yAug`. -/
theorem yAug_def {n : ℕ} (R : ℝ) (y : Fin n → ℝ) (k : Fin (n + 2)) :
    yAug R y k =
      if _ : k.val = 0 then R / 2
      else if _ : k.val = n + 1 then -R / 2
      else y ⟨k.val - 1, by omega⟩ := by rfl

/-- Initial boundary value `yAug R y 0 = R / 2`. -/
@[simp, grind =]
theorem yAug_zero {n : ℕ} (R : ℝ) (y : Fin n → ℝ) : yAug R y 0 = R / 2 := by simp [yAug_def]

/-- Interior value `yAug R y j.castSucc.succ = y j`. -/
@[simp, grind =]
theorem yAug_castSucc_succ {n : ℕ} (R : ℝ) (y : Fin n → ℝ) (j : Fin n) :
    yAug R y j.castSucc.succ = y j := by simp [yAug_def, j.isLt.ne]

/-- Terminal boundary value `yAug R y (Fin.last (n + 1)) = -R / 2`. -/
@[simp, grind =]
theorem yAug_last {n : ℕ} (R : ℝ) (y : Fin n → ℝ) :
    yAug R y (Fin.last (n + 1)) = -R / 2 := by simp [yAug_def]

/-- Unrescaled strip coordinate propagator `U_n(θ)` coupling horizontal and vertical insertion
coordinates `(x, y)` on a strip of width `R` with kink mass `m` to rapidities `θ`. -/
def coordPropagatorU {n : ℕ} (R m : ℝ) (x y : Fin n → ℝ) (θ : Fin (n + 1) → ℝ) : ℂ :=
  (∏ k : Fin (n + 1),
    Complex.exp (-(m * (yAug R y k.castSucc - yAug R y k.succ) * Real.cosh (θ k) : ℝ))) *
    ∏ j : Fin n,
      Complex.exp
        (Complex.I * (m * (Real.sinh (θ j.castSucc) - Real.sinh (θ j.succ)) * x j : ℝ))

/-- Definitional unfolding of `coordPropagatorU`. -/
theorem coordPropagatorU_def {n : ℕ} (R m : ℝ) (x y : Fin n → ℝ) (θ : Fin (n + 1) → ℝ) :
    coordPropagatorU R m x y θ =
      (∏ k : Fin (n + 1),
        Complex.exp (-(m * (yAug R y k.castSucc - yAug R y k.succ) * Real.cosh (θ k) : ℝ))) *
        ∏ j : Fin n,
          Complex.exp
            (Complex.I * (m * (Real.sinh (θ j.castSucc) - Real.sinh (θ j.succ)) * x j : ℝ)) := by
  rfl

private lemma yAug_rescaled {n : ℕ} (R : ℝ) (τ : Fin n → ℝ) (k : Fin (n + 2)) :
    yAug R (fun j => R * τ j / 2) k = R * tauAug τ k / 2 := by
  rw [yAug_def, tauAug_def]; split_ifs <;> ring

private lemma cosh_sub_one_eq_two_mul_sinh_half_sq (t : ℝ) :
    Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -(1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2 + h3

private lemma tendsto_sinh_mul_div_nhdsNE_zero (a : ℝ) :
    Tendsto (fun s : ℝ => Real.sinh (s * a) / s) (𝓝[≠] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun s : ℝ => Real.sinh (s * a)) (Real.cosh ((0 : ℝ) * a) * (1 * a)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const a).sinh
  simp only [zero_mul, Real.cosh_zero, one_mul] at hd
  exact hd.tendsto_slope_zero.congr fun s => by simp [div_eq_inv_mul]

private lemma tendsto_finset_prod_complex {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℂ} {g : ι → ℂ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun R => ∏ i ∈ s, f i R) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Small-rapidity scaling limit of the strip coordinate propagator: under
`x_j = corrScale R m * η_j`, `y_j = R * τ_j / 2`, and `θ_k ↦ √(2 / (m * R)) * θ_k`, the
rescaled propagator `exp (m * R) * coordPropagatorU` converges to `spectralKernel η τ θ`
as `R → +∞`. -/
theorem tendsto_exp_mul_coordPropagatorU {n : ℕ} {m : ℝ} (hm : 0 < m)
    (η τ : Fin n → ℝ) (θ : Fin (n + 1) → ℝ) :
    Tendsto
      (fun R : ℝ =>
        ((Real.exp (m * R) : ℝ) : ℂ) *
          coordPropagatorU R m (fun j => corrScale R m * η j)
            (fun j => R * τ j / 2) (fun k => √(2 / (m * R)) * θ k))
      atTop (𝓝 (spectralKernel η τ θ)) := by
  let s : ℝ → ℝ := fun R => √(2 / (m * R))
  have hs_tendsto : Tendsto s atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [s, div_div, mul_comm m] using
        ((tendsto_const_nhds (x := 2 / m)).div_atTop tendsto_id).sqrt
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsinh : ∀ a : ℝ, Tendsto (fun R : ℝ => Real.sinh (s R * a) / s R) atTop (𝓝 a) :=
    fun a => (tendsto_sinh_mul_div_nhdsNE_zero a).comp hs_tendsto
  have h1 : Tendsto
      (fun R : ℝ => ∏ k : Fin (n + 1),
        Complex.exp (-(deltaTau τ k * (2 * (Real.sinh (s R * (θ k / 2)) / s R) ^ 2) : ℝ)))
      atTop (𝓝 (∏ k : Fin (n + 1), Complex.exp (-(deltaTau τ k * (θ k) ^ 2 / 2 : ℝ)))) := by
    refine tendsto_finset_prod_complex _ fun k _ => ?_
    have hk : Tendsto (fun R => deltaTau τ k * (2 * (Real.sinh (s R * (θ k / 2)) / s R) ^ 2))
        atTop (𝓝 (deltaTau τ k * (θ k) ^ 2 / 2)) := by
      convert (((hsinh (θ k / 2)).pow 2).const_mul (2 : ℝ)).const_mul (deltaTau τ k) using 2; ring
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hk).neg)
  have h2 : Tendsto
      (fun R : ℝ => ∏ j : Fin n, Complex.exp (Complex.I *
        (((Real.sinh (s R * θ j.castSucc) / s R -
          Real.sinh (s R * θ j.succ) / s R) * η j : ℝ) : ℂ)))
      atTop (𝓝 (∏ j : Fin n, Complex.exp (Complex.I * ((θ j.castSucc - θ j.succ) * η j : ℝ)))) :=
    tendsto_finset_prod_complex _ fun j _ =>
      Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp
          (((hsinh (θ j.castSucc)).sub (hsinh (θ j.succ))).mul_const (η j))).const_mul Complex.I)
  rw [spectralKernel_def]
  refine (h1.mul h2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hs_ne : s R ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [coordPropagatorU_def, ← mul_assoc]
  congr 1
  · have hmR_exp : ((Real.exp (m * R) : ℝ) : ℂ) =
        ∏ k : Fin (n + 1), Complex.exp ((m * R / 2 * deltaTau τ k : ℝ) : ℂ) := by
      rw [← Complex.exp_sum, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_deltaTau,
        Complex.ofReal_exp]
      congr 2; ring
    rw [hmR_exp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Complex.exp_add]; congr 1
    rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_add]; congr 1
    have hs_sq : s R ^ 2 = 2 / (m * R) := Real.sq_sqrt (by positivity)
    have hcos := cosh_sub_one_eq_two_mul_sinh_half_sq (s R * θ k)
    rw [show s R * θ k / 2 = s R * (θ k / 2) by ring] at hcos
    change -(deltaTau τ k * (2 * (Real.sinh (s R * (θ k / 2)) / s R) ^ 2)) =
      m * R / 2 * deltaTau τ k +
        -(m * (yAug R (fun j => R * τ j / 2) k.castSucc -
            yAug R (fun j => R * τ j / 2) k.succ) * Real.cosh (s R * θ k))
    rw [yAug_rescaled, yAug_rescaled,
      show R * tauAug τ k.castSucc / 2 - R * tauAug τ k.succ / 2 =
        R / 2 * deltaTau τ k by rw [deltaTau_def]; ring,
      show m * (R / 2 * deltaTau τ k) * Real.cosh (s R * θ k) =
        m * R / 2 * deltaTau τ k +
          m * R / 2 * deltaTau τ k * (2 * Real.sinh (s R * (θ k / 2)) ^ 2) by
        linear_combination m * (R / 2 * deltaTau τ k) * hcos]
    field_simp [hs_ne, hm.ne', hR.ne'] at hs_sq ⊢
    linear_combination deltaTau τ k * 2 * Real.sinh (s R * θ k / 2) ^ 2 * hs_sq
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 2; congr 1
    have hms : m * corrScale R m = 1 / s R := by
      rw [corrScale_def]
      have hpos1 : 0 < m * √(R / (2 * m)) := by positivity
      have hpos2 : 0 < 1 / s R := by dsimp [s]; positivity
      rw [← Real.sqrt_sq hpos1.le, ← Real.sqrt_sq hpos2.le]; congr 1; dsimp [s]
      rw [mul_pow, Real.sq_sqrt (by positivity), one_div, inv_pow, Real.sq_sqrt (by positivity)]
      field_simp [hm.ne', hR.ne']
    symm
    calc m * (Real.sinh (s R * θ j.castSucc) - Real.sinh (s R * θ j.succ)) *
          (corrScale R m * η j)
        = (m * corrScale R m) *
            (Real.sinh (s R * θ j.castSucc) - Real.sinh (s R * θ j.succ)) * η j := by ring
      _ = (Real.sinh (s R * θ j.castSucc) / s R - Real.sinh (s R * θ j.succ) / s R) * η j := by
          rw [hms]; field_simp [hs_ne]

/-! ### 2. Orthant Integral Representation and Mixed Partial Derivatives -/

private lemma integral_passageProb_smul {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : StripConfig n) (f : EuclideanSpace ℝ (Fin n) → E) :
    (∫ u : Fin n → ℝ,
        passageProb { c with x := u } •
          f (WithLp.toLp 2 fun j => √2 / (corrScale c.R c.m * kappaFactor (c.tau j)) * u j)) =
      ∫ w : EuclideanSpace ℝ (Fin n),
        f w ∂(ProbabilityTheory.multivariateGaussian 0 c.corrMatrix) := by
  let a : Fin n → ℝ := fun j => √2 / (corrScale c.R c.m * kappaFactor (c.tau j))
  have ha_pos : ∀ j, 0 < a j := fun j =>
    div_pos (Real.sqrt_pos.mpr two_pos)
      (mul_pos (corrScale_pos c.hR c.hm) (kappaFactor_pos (c.abs_tau_lt_one j)))
  have hprod_pos : 0 < ∏ j : Fin n, a j := Finset.prod_pos fun j _ => ha_pos j
  have hprod_a : (∏ j : Fin n, a j) =
      (2 : ℝ) ^ ((n : ℝ) / 2) /
        ((corrScale c.R c.m) ^ n * ∏ j : Fin n, kappaFactor (c.tau j)) := by
    simp only [a, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' (Matrix.diagonal a)
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    { toFun := fun u j => a j * u j
      invFun := fun v j => (a j)⁻¹ * v j
      left_inv := fun u => by ext j; simp [(ha_pos j).ne']
      right_inv := fun v => by ext j; simp [(ha_pos j).ne']
      measurable_toFun := measurable_pi_iff.mpr fun j =>
        measurable_const.mul (measurable_pi_apply j)
      measurable_invFun := measurable_pi_iff.mpr fun j =>
        measurable_const.mul (measurable_pi_apply j) }
  have hLe : (L : (Fin n → ℝ) → (Fin n → ℝ)) = e := by
    ext u j; simp [L, e, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hdetL : LinearMap.det L = ∏ j : Fin n, a j := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
  have hmap : Measure.map e (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal (∏ j : Fin n, a j)⁻¹ • (volume : Measure (Fin n → ℝ)) := by
    rw [← hLe, Real.map_linearMap_volume_pi_eq_smul_volume_pi (hdetL ▸ hprod_pos.ne'),
      hdetL, abs_of_pos (inv_pos.mpr hprod_pos)]
  let g : (Fin n → ℝ) → E := fun v =>
    TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix (WithLp.toLp 2 v) •
      f (WithLp.toLp 2 v)
  have hfn : ∀ u : Fin n → ℝ,
      passageProb { c with x := u } • f (WithLp.toLp 2 fun j => a j * u j) =
        (∏ j : Fin n, a j) • g (e u) := fun u => by
    have hchi : (fun j : Fin n => √2 * ({ c with x := u } : StripConfig n).chi j) = e u := by
      ext j; change √2 * ({ c with x := u } : StripConfig n).chi j = a j * u j
      dsimp only [a]; rw [StripConfig.chi_def, chiVar_def, rescaledX_def, StripConfig.tau_def]; ring
    rw [passageProb_def]
    change ((2 : ℝ) ^ ((n : ℝ) / 2) /
        ((corrScale c.R c.m) ^ n * ∏ j : Fin n, kappaFactor (c.tau j)) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix
          (WithLp.toLp 2 fun j => √2 * ({ c with x := u } : StripConfig n).chi j)) •
        f (WithLp.toLp 2 (e u)) = _
    rw [← hprod_a, hchi, mul_smul]
  change (∫ u : Fin n → ℝ, passageProb { c with x := u } •
      f (WithLp.toLp 2 fun j => a j * u j)) = _
  simp_rw [hfn]
  rw [integral_smul, ← MeasureTheory.integral_map_equiv e g, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hprod_pos.le), smul_smul,
    mul_inv_cancel₀ hprod_pos.ne', one_smul]
  have hmp := (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin n) =>
      TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix w • f w)
  change (∫ v : Fin n → ℝ,
      TauCeti.Probability.multivariateGaussianPDFReal 0 c.corrMatrix (WithLp.toLp 2 v) •
        f (WithLp.toLp 2 v)) = _
  rw [hmp, TauCeti.Probability.multivariateGaussian_eq_withDensity c.corrMatrix_posDef 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 c.corrMatrix)
      (ae_of_all _ fun w => TauCeti.Probability.multivariateGaussianPDF_lt_top 0 c.corrMatrix w)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only; rw [TauCeti.Probability.toReal_multivariateGaussianPDF]

/-- Orthant integral representation of `gaussianCDF` evaluated at `√2 * c.chi` in terms of the
joint passage probability density `passageProb`. -/
theorem gaussianCDF_chi_eq_integral_passageProb {n : ℕ} (c : StripConfig n) :
    gaussianCDF c.corrMatrix (fun j => √2 * c.chi j) =
      ∫ u : Fin n → ℝ,
        passageProb { c with x := u } *
          ∏ j : Fin n, (Set.Iic (c.x j)).indicator (fun _ => (1 : ℝ)) (u j) := by
  let z : Fin n → ℝ := fun j => √2 * c.chi j
  have hm : MeasurableSet (gaussianOrthantSet z) := by
    rw [show gaussianOrthantSet z =
      ⋂ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹' Set.Iic (z j) by ext w; simp]
    exact MeasurableSet.iInter fun j =>
      measurableSet_Iic.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  rw [gaussianCDF_def, ← measureReal_def, ← integral_indicator_one hm,
    ← integral_passageProb_smul c ((gaussianOrthantSet z).indicator 1)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only; rw [smul_eq_mul]; congr 1
  have hmem : (WithLp.toLp 2 fun j =>
      √2 / (corrScale c.R c.m * kappaFactor (c.tau j)) * u j) ∈ gaussianOrthantSet z ↔
      ∀ j : Fin n, u j ≤ c.x j := by
    rw [mem_gaussianOrthantSet]
    refine forall_congr' fun j => ?_
    have hscale_pos : 0 < √2 / (corrScale c.R c.m * kappaFactor (c.tau j)) :=
      div_pos (Real.sqrt_pos.mpr two_pos)
        (mul_pos (corrScale_pos c.hR c.hm) (kappaFactor_pos (c.abs_tau_lt_one j)))
    have hrhs : z j = √2 / (corrScale c.R c.m * kappaFactor (c.tau j)) * c.x j := by
      dsimp [z]; rw [StripConfig.chi_def, chiVar_def, rescaledX_def, StripConfig.tau_def]; ring
    change √2 / (corrScale c.R c.m * kappaFactor (c.tau j)) * u j ≤ z j ↔ _
    rw [hrhs, mul_le_mul_iff_right₀ hscale_pos]
  by_cases hu : ∀ j : Fin n, u j ≤ c.x j
  · rw [Set.indicator_of_mem (hmem.mpr hu), Pi.one_apply]
    exact (Finset.prod_eq_one fun j _ =>
      Set.indicator_of_mem (show u j ∈ Set.Iic (c.x j) from hu j) _).symm
  · rw [Set.indicator_of_notMem (mt hmem.mp hu)]
    push Not at hu; rcases hu with ⟨j, hxj⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j)
      (Set.indicator_of_notMem (show u j ∉ Set.Iic (c.x j) from hxj.not_ge) _)).symm

/-- Decomposition of `stripClusterFun` into `2 ^ n` times the orthant integral of `passageProb`
plus `stripResidualFun`. -/
theorem stripClusterFun_eq_orthant_integral_add_residual {n : ℕ} (c : StripConfig n) :
    stripClusterFun c =
      (2 : ℝ) ^ n *
        (∫ u : Fin n → ℝ,
          passageProb { c with x := u } *
            ∏ j : Fin n, (Set.Iic (c.x j)).indicator (fun _ => (1 : ℝ)) (u j)) +
        stripResidualFun c := by
  rw [stripClusterFun_eq_add_stripResidualFun, gaussianCDF_chi_eq_integral_passageProb]

/-- Iterated horizontal mixed partial derivative operator `∂_{x_0} ⋯ ∂_{x_{n - 1}}` acting on
functions `(Fin n → ℝ) → ℝ` in coordinate order. -/
def mixedPartialX : ∀ {n : ℕ}, ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, F, x => F x
  | _ + 1, F, x =>
      deriv (fun t => mixedPartialX (fun x' => F (Fin.cons t x')) (Fin.tail x)) (x 0)

/-- Definitional unfolding of `mixedPartialX`. -/
theorem mixedPartialX_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    mixedPartialX F x =
      match n, F, x with
      | 0, F, x => F x
      | _ + 1, F, x =>
          deriv (fun t => mixedPartialX (fun x' => F (Fin.cons t x')) (Fin.tail x)) (x 0) := by
  cases n <;> rfl

/-- Base case `mixedPartialX F x = F x` for `n = 0`. -/
@[simp, grind =]
theorem mixedPartialX_zero (F : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) :
    mixedPartialX F x = F x := by rfl

/-- Recursive step for `mixedPartialX` on `Fin (m + 1) → ℝ`. -/
@[simp, grind =]
theorem mixedPartialX_succ {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) (x : Fin (m + 1) → ℝ) :
    mixedPartialX F x =
      deriv (fun t => mixedPartialX (fun x' => F (Fin.cons t x')) (Fin.tail x)) (x 0) := by rfl

/-- If `F : (Fin n → ℝ) → ℝ` is independent of at least one coordinate `j₀`, then its full
mixed horizontal partial derivative `mixedPartialX F` vanishes identically. -/
theorem mixedPartialX_of_coord_indep {n : ℕ} {F : (Fin n → ℝ) → ℝ} (j₀ : Fin n)
    (hind : ∀ (x : Fin n → ℝ) (t : ℝ), F (Function.update x j₀ t) = F x) (x : Fin n → ℝ) :
    mixedPartialX F x = 0 := by
  induction n with
  | zero => exact Fin.elim0 j₀
  | succ m ih =>
    rw [mixedPartialX_succ]
    rcases Fin.eq_zero_or_eq_succ j₀ with rfl | ⟨i, rfl⟩
    · have hconst : ∀ t : ℝ,
          mixedPartialX (fun x' => F (Fin.cons t x')) (Fin.tail x) =
            mixedPartialX (fun x' => F (Fin.cons 0 x')) (Fin.tail x) := fun t => by
        congr 1; ext x'
        have hupd : Fin.cons (α := fun _ => ℝ) t x' =
            Function.update (Fin.cons (α := fun _ => ℝ) 0 x') 0 t := by
          ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨l, rfl⟩ <;> simp
        change F (Fin.cons (α := fun _ => ℝ) t x') = F (Fin.cons (α := fun _ => ℝ) 0 x')
        rw [hupd, hind]
      simp_rw [hconst]; exact deriv_const (x 0) _
    · have hzero : ∀ t : ℝ, mixedPartialX (fun x' => F (Fin.cons t x')) (Fin.tail x) = 0 :=
        fun t => ih i (fun x' s => by
          have hupd : Fin.cons (α := fun _ => ℝ) t (Function.update x' i s) =
              Function.update (Fin.cons (α := fun _ => ℝ) t x') i.succ s := by
            ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨l, rfl⟩
            · simp [(Fin.succ_ne_zero i).symm]
            · by_cases hl : l = i <;> simp [hl]
          change F (Fin.cons (α := fun _ => ℝ) t (Function.update x' i s)) =
            F (Fin.cons (α := fun _ => ℝ) t x')
          rw [hupd, hind]) (Fin.tail x)
      simp_rw [hzero]; exact deriv_const (x 0) (0 : ℝ)

private def HasMixedPartialX : ∀ {n : ℕ}, ((Fin n → ℝ) → ℝ) → ((Fin n → ℝ) → ℝ) → Prop
  | 0, F, G => F = G
  | _ + 1, F, G =>
      ∃ H : ℝ → (Fin _ → ℝ) → ℝ,
        (∀ s : ℝ, HasMixedPartialX (fun x' => F (Fin.cons s x')) (H s)) ∧
          ∀ x : Fin (_ + 1) → ℝ, HasDerivAt (fun s => H s (Fin.tail x)) (G x) (x 0)

private lemma HasMixedPartialX.eval {n : ℕ} {F G : (Fin n → ℝ) → ℝ}
    (h : HasMixedPartialX F G) (x : Fin n → ℝ) : mixedPartialX F x = G x := by
  induction n with
  | zero => exact congrFun h x
  | succ m ih =>
    rcases h with ⟨H, hH, hd⟩
    rw [mixedPartialX_succ, show (fun s => mixedPartialX (fun x' => F (Fin.cons s x'))
      (Fin.tail x)) = fun s => H s (Fin.tail x) from funext fun s => ih (hH s) (Fin.tail x)]
    exact (hd x).deriv

private lemma HasMixedPartialX.const_mul {n : ℕ} {F G : (Fin n → ℝ) → ℝ}
    (c : ℝ) (h : HasMixedPartialX F G) :
    HasMixedPartialX (fun x => c * F x) (fun x => c * G x) := by
  induction n with
  | zero => simp only [HasMixedPartialX] at h ⊢; ext x; simp [h]
  | succ m ih =>
    rcases h with ⟨H, hH, hd⟩
    exact ⟨fun s x' => c * H s x', fun s => ih (hH s), fun x => (hd x).const_mul c⟩

private lemma HasMixedPartialX.sub {n : ℕ} {F₁ G₁ F₂ G₂ : (Fin n → ℝ) → ℝ}
    (h₁ : HasMixedPartialX F₁ G₁) (h₂ : HasMixedPartialX F₂ G₂) :
    HasMixedPartialX (fun x => F₁ x - F₂ x) (fun x => G₁ x - G₂ x) := by
  induction n with
  | zero => simp only [HasMixedPartialX] at h₁ h₂ ⊢; ext x; simp [h₁, h₂]
  | succ m ih =>
    rcases h₁ with ⟨H₁, hH₁, hd₁⟩; rcases h₂ with ⟨H₂, hH₂, hd₂⟩
    exact ⟨fun s x' => H₁ s x' - H₂ s x', fun s => ih (hH₁ s) (hH₂ s),
      fun x => (hd₁ x).sub (hd₂ x)⟩

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of the joint passage probability `passageProb { c with x := u }` in the horizontal
coordinate vector `u : Fin n → ℝ`. -/
theorem continuous_passageProb_x {n : ℕ} (c : StripConfig n) :
    Continuous (fun u : Fin n → ℝ => passageProb { c with x := u }) := by
  rw [show (fun u : Fin n → ℝ => passageProb { c with x := u }) =
      fun u => (corrScale c.R c.m) ^ (-(n : ℤ)) * normFactorN c.tau *
        Real.exp (-quadFormB ({ c with x := u } : StripConfig n).eta c.tau) from
    funext fun u => passageProb_eq_normFactor_exp { c with x := u }]
  have heta : ∀ k : Fin (n + 2),
      Continuous (fun u : Fin n → ℝ => etaAug ({ c with x := u } : StripConfig n).eta k) :=
    fun k => by simp only [etaAug_def, StripConfig.eta_def, rescaledX_def]; split_ifs <;> fun_prop
  refine continuous_const.mul (Real.continuous_exp.comp (Continuous.neg ?_))
  simp only [quadFormB_def]
  exact continuous_const.mul (continuous_finset_sum_real _ fun m _ =>
    (((heta m.castSucc).sub (heta m.succ)).pow 2).div_const _)

/-- Uniform factorized Gaussian tail bound on `passageProb { c with x := u }` over `Fin n → ℝ`. -/
theorem exists_gaussian_bound_passageProb {n : ℕ} (c : StripConfig n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ α : ℝ, 0 < α ∧
      ∀ u : Fin n → ℝ, |passageProb { c with x := u }| ≤
        C * ∏ j : Fin n, Real.exp (-α * (u j) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨|passageProb { c with x := 0 }|, abs_nonneg _, 1, one_pos, fun u => by
      rw [Subsingleton.elim u 0]; simp⟩
  · let B := precisionMatrixB c.tau
    have hB : B.PosDef := precisionMatrixB_posDef c.tau c.tau_top c.tau_strictAnti c.tau_bot
    let q : EuclideanSpace ℝ (Fin n) → ℝ := fun v => (v : Fin n → ℝ) ⬝ᵥ B.mulVec v
    have hq_cont : Continuous q := by
      simp only [q, dotProduct, Matrix.mulVec]
      exact continuous_finset_sum_real _ fun i _ =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul (continuous_finset_sum_real _ fun j _ =>
          continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
    obtain ⟨v₀, hv₀S, hv₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩ hq_cont.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀S
    have hm₀_pos : 0 < q v₀ := by
      refine hB.dotProduct_mulVec_pos fun h0 => ?_
      have : v₀ = 0 := by ext i; exact congrFun h0 i
      simp [this] at hv₀_norm
    have hq_ge : ∀ v : EuclideanSpace ℝ (Fin n), q v₀ * ∑ j : Fin n, (v j) ^ 2 ≤ q v := fun v => by
      have hnorm_sq : ‖v‖ ^ 2 = ∑ j : Fin n, (v j) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp [Real.norm_eq_abs, sq_abs]
      rw [← hnorm_sq]
      by_cases hv : ‖v‖ = 0
      · have hv0 : (v : Fin n → ℝ) = 0 := by ext j; simp [norm_eq_zero.mp hv]
        simp [hv, q, hv0]
      · have hmin : q v₀ ≤ ‖v‖⁻¹ ^ 2 * q v := by
          have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere 0 1 := by simp [norm_smul, hv]
          have hle0 : q v₀ ≤ q (‖v‖⁻¹ • v) := hv₀_min hmem
          have hq_smul : q (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * q v := by
            dsimp only [q]
            change (‖v‖⁻¹ • (v : Fin n → ℝ)) ⬝ᵥ B.mulVec (‖v‖⁻¹ • (v : Fin n → ℝ)) =
              ‖v‖⁻¹ ^ 2 * ((v : Fin n → ℝ) ⬝ᵥ B.mulVec (v : Fin n → ℝ))
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
            ring
          linarith
        have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
        have hinv : ‖v‖⁻¹ ^ 2 * q v * ‖v‖ ^ 2 = q v := by field_simp [hv]
        linarith
    let lam := corrScale c.R c.m
    have hlam_pos : 0 < lam := corrScale_pos c.hR c.hm
    let C := lam ^ (-(n : ℤ)) * normFactorN c.tau
    have hC_nonneg : 0 ≤ C := by
      dsimp only [C]; rw [normFactorN_def]
      exact mul_nonneg (zpow_nonneg hlam_pos.le _) (mul_nonneg
        (mul_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _))
          (Real.rpow_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) _))
        (Finset.prod_nonneg fun k _ =>
          Real.rpow_nonneg (deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot k).le _))
    let α := q v₀ / lam ^ 2
    refine ⟨C, hC_nonneg, α, div_pos hm₀_pos (sq_pos_of_pos hlam_pos), fun u => ?_⟩
    rw [abs_of_nonneg (passageProb_nonneg { c with x := u }),
      passageProb_eq_normFactor_exp { c with x := u }, ← Real.exp_sum]
    change C * Real.exp (-quadFormB ({ c with x := u } : StripConfig n).eta c.tau) ≤ _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_nonneg
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => u j / lam
    have hle := hq_ge v
    have hsum : (∑ j : Fin n, -α * (u j) ^ 2) = -(q v₀ * ∑ j : Fin n, (v j) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp [v, α]; field_simp [hlam_pos.ne']
    rw [quadFormB_eq_mulVec, hsum]; exact neg_le_neg hle

private lemma integral_Iic_eq_add_intervalIntegral {f : ℝ → ℝ} (hf : Integrable f volume) (s : ℝ) :
    ∫ t in Set.Iic s, f t = (∫ t in Set.Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..s, f t := by
  rcases le_total 0 s with hs | hs
  · have hunion : Set.Iic s = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 s := by
      ext t; simp only [mem_Iic, mem_union, mem_Ioc]
      exact ⟨fun h => (le_or_gt t 0).imp_right fun ht => ⟨ht, h⟩,
        fun h => h.elim (fun h0 => h0.trans hs) And.right⟩
    rw [hunion, intervalIntegral.integral_of_le hs,
      setIntegral_union
        (Set.disjoint_left.mpr fun t h1 h2 => (Set.mem_Iic.mp h1).not_gt (Set.mem_Ioc.mp h2).1)
        measurableSet_Ioc hf.integrableOn hf.integrableOn]
  · have hunion : Set.Iic (0 : ℝ) = Set.Iic s ∪ Set.Ioc s 0 := by
      ext t; simp only [mem_Iic, mem_union, mem_Ioc]
      exact ⟨fun h => (le_or_gt t s).imp_right fun ht => ⟨ht, h⟩,
        fun h => h.elim (fun hs' => hs'.trans hs) And.right⟩
    have h0 : ∫ t in Set.Iic (0 : ℝ), f t = (∫ t in Set.Iic s, f t) + ∫ t in Set.Ioc s 0, f t := by
      rw [hunion]
      exact setIntegral_union
        (Set.disjoint_left.mpr fun t h1 h2 => (Set.mem_Iic.mp h1).not_gt (Set.mem_Ioc.mp h2).1)
        measurableSet_Ioc hf.integrableOn hf.integrableOn
    rw [intervalIntegral.integral_of_ge hs]; linarith

private lemma hasDerivAt_integral_Iic {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ t in Set.Iic s, f t) (f s₀) s₀ := by
  rw [funext (integral_Iic_eq_add_intervalIntegral hf_int)]
  exact (intervalIntegral.integral_hasDerivAt_right hf_int.intervalIntegrable
    (hf_cont.stronglyMeasurableAtFilter volume (𝓝 s₀)) hf_cont.continuousAt).const_add
    (∫ t in Set.Iic (0 : ℝ), f t)

private lemma integral_pi_insertNth {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin (m + 1)) (f : (Fin (m + 1) → ℝ) → E) :
    ∫ u : Fin (m + 1) → ℝ, f u = ∫ z : ℝ × (Fin m → ℝ), f (i.insertNth z.1 z.2) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  rw [(hmp.integral_comp e.measurableEmbedding f).symm]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl

private lemma integrable_pi_insertNth_iff {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (i : Fin (m + 1)) (f : (Fin (m + 1) → ℝ) → E) :
    Integrable (fun z : ℝ × (Fin m → ℝ) => f (i.insertNth z.1 z.2)) volume ↔
      Integrable f volume := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  rw [show (fun z : ℝ × (Fin m → ℝ) => f (i.insertNth z.1 z.2)) = f ∘ e by
    ext z; dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl]
  exact hmp.integrable_comp_emb e.measurableEmbedding

private lemma integral_pi_insertNth_swap {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin (m + 1)) {f : (Fin (m + 1) → ℝ) → E} (hf : Integrable f volume) :
    ∫ u : Fin (m + 1) → ℝ, f u = ∫ u' : Fin m → ℝ, ∫ t : ℝ, f (i.insertNth t u') := by
  have hint : Integrable (fun z : ℝ × (Fin m → ℝ) => f (i.insertNth z.1 z.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_pi_insertNth_iff i f).mpr hf
  rw [integral_pi_insertNth i f, Measure.volume_eq_prod, ← integral_prod_swap,
    integral_prod (fun z : (Fin m → ℝ) × ℝ => f (i.insertNth z.swap.1 z.swap.2)) hint.swap]
  rfl

private def affineOrthantIntegral {n : ℕ} (a b : ℝ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ u : Fin n → ℝ,
    g u * ∏ j : Fin n, (a * (Set.Iic (x j)).indicator (fun _ => (1 : ℝ)) (u j) + b)

private lemma hasMixedPartialX_affineOrthantIntegral (a b : ℝ) :
    ∀ {n : ℕ} {g : (Fin n → ℝ) → ℝ}, Continuous g →
      ∀ {C α : ℝ}, 0 ≤ C → 0 < α →
      (∀ u : Fin n → ℝ, |g u| ≤ C * ∏ j : Fin n, Real.exp (-α * (u j) ^ 2)) →
      HasMixedPartialX (affineOrthantIntegral a b g) (fun x => a ^ n * g x)
  | 0, g, _, _, _, _, _, _ => by
    simp only [HasMixedPartialX]; ext x
    have huniv : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [measureReal_def, volume_pi, Measure.pi_univ]; simp
    rw [affineOrthantIntegral, integral_unique, huniv, one_smul]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, one_mul]
    exact congrArg g (Subsingleton.elim _ x)
  | m + 1, g, hg_cont, C, α, hC, hα, hg_bound => by
    have hdom_1d : Integrable (fun t : ℝ => Real.exp (-α * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq hα
    have hcons1 : ∀ u' : Fin m → ℝ,
        Continuous (fun t : ℝ => Fin.cons (α := fun _ => ℝ) t u') := fun _ =>
      continuous_pi fun j => Fin.cases continuous_id (fun _ => continuous_const) j
    have hcons2 : ∀ t : ℝ,
        Continuous (fun u' : Fin m → ℝ => Fin.cons (α := fun _ => ℝ) t u') := fun _ =>
      continuous_pi fun j => Fin.cases continuous_const (fun i => continuous_apply i) j
    let M : ℝ := |a| + |b|
    have hM_nonneg : 0 ≤ M := add_nonneg (abs_nonneg a) (abs_nonneg b)
    have hfactor_le : ∀ t x₀ : ℝ,
        |a * (Set.Iic x₀).indicator (fun _ => (1 : ℝ)) t + b| ≤ M := fun t x₀ => by
      by_cases ht : t ≤ x₀
      · rw [Set.indicator_of_mem ht, mul_one]; exact abs_add_le a b
      · rw [Set.indicator_of_notMem ht, mul_zero, zero_add]
        exact le_add_of_nonneg_left (abs_nonneg a)
    let I1 : ℝ := ∫ t : ℝ, Real.exp (-α * t ^ 2)
    have hI1_nonneg : 0 ≤ I1 := integral_nonneg fun _ => (Real.exp_pos _).le
    let gSlice : ℝ → (Fin m → ℝ) → ℝ := fun s u' =>
      a * (∫ t in Set.Iic s, g (Fin.cons t u')) + b * ∫ t : ℝ, g (Fin.cons t u')
    have hslice_dom : ∀ (u' : Fin m → ℝ) (t : ℝ),
        |g (Fin.cons t u')| ≤ C * Real.exp (-α * t ^ 2) := fun u' t => by
      have hb := hg_bound (Fin.cons t u')
      rw [Fin.prod_univ_succ, Fin.cons_zero] at hb
      have hprod_le : ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) ≤ 1 := by
        rw [← Real.exp_sum, Real.exp_le_one_iff]
        exact Finset.sum_nonpos fun i _ => by nlinarith [sq_nonneg (u' i)]
      calc |g (Fin.cons t u')|
          ≤ C * (Real.exp (-α * t ^ 2) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2)) := by
            simpa using hb
        _ ≤ C * (Real.exp (-α * t ^ 2) * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le) hC
        _ = C * Real.exp (-α * t ^ 2) := by ring
    have hgSlice_cont : ∀ s : ℝ, Continuous (gSlice s) := fun s => by
      have hc1 : Continuous (fun u' : Fin m → ℝ => ∫ t in Set.Iic s, g (Fin.cons t u')) := by
        rw [show (fun u' : Fin m → ℝ => ∫ t in Set.Iic s, g (Fin.cons t u')) =
          fun u' => ∫ t : ℝ, (Set.Iic s).indicator (fun t => g (Fin.cons t u')) t by
          ext u'; rw [integral_indicator measurableSet_Iic]]
        refine continuous_of_dominated (bound := fun t => C * Real.exp (-α * t ^ 2))
          (fun u' => (hg_cont.comp (hcons1 u')).aestronglyMeasurable.indicator measurableSet_Iic)
          (fun u' => ae_of_all _ fun t => ?_) (hdom_1d.const_mul C) (ae_of_all _ fun t => ?_)
        · by_cases ht : t ≤ s
          · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), Real.norm_eq_abs]
            exact hslice_dom u' t
          · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp ht), norm_zero]
            exact mul_nonneg hC (Real.exp_pos _).le
        · by_cases ht : t ≤ s
          · have hfun :
                (fun u' : Fin m → ℝ =>
                  (Set.Iic s).indicator (fun t => g (Fin.cons t u')) t) =
                fun u' => g (Fin.cons t u') := by
              ext u'; exact Set.indicator_of_mem (Set.mem_Iic.mpr ht) _
            rw [hfun]; exact hg_cont.comp (hcons2 t)
          · have hfun :
                (fun u' : Fin m → ℝ =>
                  (Set.Iic s).indicator (fun t => g (Fin.cons t u')) t) =
                fun _ => 0 := by
              ext u'; exact Set.indicator_of_notMem (mt Set.mem_Iic.mp ht) _
            rw [hfun]; exact continuous_const
      have hc2 : Continuous (fun u' : Fin m → ℝ => ∫ t : ℝ, g (Fin.cons t u')) :=
        continuous_of_dominated (bound := fun t => C * Real.exp (-α * t ^ 2))
          (fun u' => (hg_cont.comp (hcons1 u')).aestronglyMeasurable)
          (fun u' => ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hslice_dom u' t)
          (hdom_1d.const_mul C) (ae_of_all _ fun t => hg_cont.comp (hcons2 t))
      exact (continuous_const.mul hc1).add (continuous_const.mul hc2)
    have hslice_int : ∀ u' : Fin m → ℝ, Integrable (fun t : ℝ => g (Fin.cons t u')) volume :=
      fun u' => (hdom_1d.const_mul C).mono' (hg_cont.comp (hcons1 u')).aestronglyMeasurable
        (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hslice_dom u' t)
    have hgSlice_bound : ∀ (s : ℝ) (u' : Fin m → ℝ),
        |gSlice s u'| ≤ (M * C * I1) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := fun s u' => by
      have hint_norm : Integrable (fun t : ℝ => ‖g (Fin.cons t u')‖) volume := (hslice_int u').norm
      have hfull_le : (∫ t : ℝ, ‖g (Fin.cons t u')‖) ≤
          (C * I1) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := by
        calc (∫ t : ℝ, ‖g (Fin.cons t u')‖)
            ≤ ∫ t : ℝ, (C * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2)) * Real.exp (-α * t ^ 2) := by
              refine integral_mono hint_norm (hdom_1d.const_mul _) fun t => ?_
              rw [Real.norm_eq_abs]
              have hb := hg_bound (Fin.cons t u')
              rw [Fin.prod_univ_succ, Fin.cons_zero] at hb
              simpa [mul_assoc, mul_left_comm, mul_comm] using hb
          _ = (C * I1) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := by
              rw [integral_const_mul]; dsimp [I1]; ring
      have hIic_le : |∫ t in Set.Iic s, g (Fin.cons t u')| ≤
          (C * I1) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans
          ((setIntegral_le_integral hint_norm (ae_of_all _ fun _ => norm_nonneg _)).trans hfull_le)
      have hR_le : |∫ t : ℝ, g (Fin.cons t u')| ≤
          (C * I1) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans hfull_le
      calc |gSlice s u'|
          ≤ |a| * |∫ t in Set.Iic s, g (Fin.cons t u')| + |b| * |∫ t : ℝ, g (Fin.cons t u')| := by
            dsimp [gSlice]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ |a| * ((C * I1) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2)) +
              |b| * ((C * I1) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left hIic_le (abs_nonneg a))
              (mul_le_mul_of_nonneg_left hR_le (abs_nonneg b))
        _ = (M * C * I1) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := by dsimp [M]; ring
    have horth_eq : ∀ (s : ℝ) (x' : Fin m → ℝ),
        affineOrthantIntegral a b g (Fin.cons s x') =
          affineOrthantIntegral a b (gSlice s) x' := fun s x' => by
      have hf_m1 : Integrable (fun u : Fin (m + 1) → ℝ =>
          g u * ∏ j : Fin (m + 1),
            (a * (Set.Iic (Fin.cons (α := fun _ => ℝ) s x' j)).indicator
              (fun _ => (1 : ℝ)) (u j) + b)) volume := by
        refine ((Integrable.fintype_prod fun _ : Fin (m + 1) => hdom_1d).const_mul
          (C * M ^ (m + 1))).mono' ?_ (ae_of_all _ fun u => ?_)
        · exact hg_cont.aestronglyMeasurable.mul (Finset.measurable_prod _ fun j _ =>
            (measurable_const.mul (measurable_const.indicator
              (measurableSet_Iic.preimage (measurable_pi_apply j)))).add
              measurable_const).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          have hp_le : |∏ j : Fin (m + 1),
              (a * (Set.Iic (Fin.cons (α := fun _ => ℝ) s x' j)).indicator
                (fun _ => (1 : ℝ)) (u j) + b)| ≤ M ^ (m + 1) := by
            rw [Finset.abs_prod]
            calc (∏ j : Fin (m + 1),
                  |a * (Set.Iic (Fin.cons (α := fun _ => ℝ) s x' j)).indicator
                    (fun _ => (1 : ℝ)) (u j) + b|)
                ≤ ∏ _j : Fin (m + 1), M := by gcongr; exact hfactor_le (u _) _
              _ = M ^ (m + 1) := by simp
          calc |g u| * |∏ j : Fin (m + 1), _|
              ≤ (C * ∏ j : Fin (m + 1), Real.exp (-α * (u j) ^ 2)) * M ^ (m + 1) :=
                mul_le_mul (hg_bound u) hp_le (abs_nonneg _)
                  (mul_nonneg hC (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
            _ = (C * M ^ (m + 1)) * ∏ j : Fin (m + 1), Real.exp (-α * (u j) ^ 2) := by ring
      rw [affineOrthantIntegral, integral_pi_insertNth_swap 0 hf_m1, affineOrthantIntegral]
      refine integral_congr_ae (ae_of_all _ fun u' => ?_)
      dsimp only [gSlice]
      have hins0 : ∀ t : ℝ,
          (0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) t u' = Fin.cons t u' := fun t => by
        ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩ <;> simp
      have hsplit : ∀ t : ℝ,
          g ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) t u') * (∏ j : Fin (m + 1),
            (a * (Set.Iic (Fin.cons (α := fun _ => ℝ) s x' j)).indicator (fun _ => (1 : ℝ))
              ((0 : Fin (m + 1)).insertNth (α := fun _ => ℝ) t u' j) + b)) =
          (a * (Set.Iic s).indicator (fun t => g (Fin.cons t u')) t + b * g (Fin.cons t u')) *
            ∏ i : Fin m, (a * (Set.Iic (x' i)).indicator (fun _ => (1 : ℝ)) (u' i) + b) :=
        fun t => by
          rw [hins0 t, Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, ← mul_assoc]; congr 1
          by_cases ht : t ∈ Set.Iic s <;> { simp [ht]; ring }
      simp_rw [hsplit]
      rw [integral_mul_const]; congr 1
      rw [integral_add (((hslice_int u').indicator measurableSet_Iic).const_mul a)
        ((hslice_int u').const_mul b), integral_const_mul, integral_const_mul,
        integral_indicator measurableSet_Iic]
    refine ⟨fun s x' => a ^ m * gSlice s x', fun s => ?_, fun x => ?_⟩
    · simpa [funext (horth_eq s)] using hasMixedPartialX_affineOrthantIntegral a b
        (hgSlice_cont s) (mul_nonneg (mul_nonneg hM_nonneg hC) hI1_nonneg) hα (hgSlice_bound s)
    · have hd_Iic := hasDerivAt_integral_Iic
        (hg_cont.comp (hcons1 (Fin.tail x))) (hslice_int (Fin.tail x)) (x 0)
      have hd_slice : HasDerivAt (fun s => gSlice s (Fin.tail x))
          (a * g (Fin.cons (x 0) (Fin.tail x))) (x 0) := by
        dsimp only [gSlice]
        simpa using (hd_Iic.const_mul a).add_const (b * ∫ t : ℝ, g (Fin.cons t (Fin.tail x)))
      simpa [pow_succ, Fin.cons_self_tail, mul_assoc] using hd_slice.const_mul (a ^ m)

private lemma hasMixedPartialX_gaussianCDF_chi {n : ℕ} (c : StripConfig n) :
    HasMixedPartialX
      (fun x => gaussianCDF c.corrMatrix (fun j => √2 * ({ c with x := x } : StripConfig n).chi j))
      (fun x => passageProb { c with x := x }) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_gaussian_bound_passageProb c
  have h := hasMixedPartialX_affineOrthantIntegral (1 : ℝ) 0 (continuous_passageProb_x c)
    hC hα hbound
  have heq : (fun x => gaussianCDF c.corrMatrix
      (fun j => √2 * ({ c with x := x } : StripConfig n).chi j)) =
      affineOrthantIntegral (1 : ℝ) 0 (fun u => passageProb { c with x := u }) := by
    ext x
    have hc : ({ c with x := x } : StripConfig n).corrMatrix = c.corrMatrix := rfl
    rw [← hc, gaussianCDF_chi_eq_integral_passageProb { c with x := x }, affineOrthantIntegral]
    simp
  rw [← heq] at h; simpa only [one_pow, one_mul] using h

private lemma hasMixedPartialX_stripClusterFun {n : ℕ} (c : StripConfig n) :
    HasMixedPartialX
      (fun x => stripClusterFun { c with x := x })
      (fun x => (2 : ℝ) ^ n * passageProb { c with x := x }) := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_gaussian_bound_passageProb c
  have h := hasMixedPartialX_affineOrthantIntegral (2 : ℝ) (-1) (continuous_passageProb_x c)
    hC hα hbound
  have heq : (fun x => stripClusterFun { c with x := x }) =
      affineOrthantIntegral (2 : ℝ) (-1) (fun u => passageProb { c with x := u }) := by
    ext x
    rw [stripClusterFun_eq_integral_passageProb { c with x := x }, affineOrthantIntegral]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    refine congrArg (passageProb { c with x := u } * ·) (Finset.prod_congr rfl fun j _ => ?_)
    by_cases hj : u j ≤ x j
    · simp only [hj, ↓reduceIte]
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr hj)]; ring
    · simp only [hj, ↓reduceIte]
      rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hj)]; ring
  rw [← heq] at h; exact h

/-- Mixed horizontal partial derivative of `gaussianCDF` evaluated at `√2 * chi` recovers the
joint passage probability density `passageProb c`. -/
theorem mixedPartialX_gaussianCDF_chi {n : ℕ} (c : StripConfig n) :
    mixedPartialX
        (fun x => gaussianCDF c.corrMatrix
          (fun j => √2 * ({ c with x := x } : StripConfig n).chi j))
        c.x =
      passageProb c :=
  (hasMixedPartialX_gaussianCDF_chi c).eval c.x

/-- Mixed horizontal partial derivative of `stripClusterFun` equals `2 ^ n * passageProb c`. -/
theorem mixedPartialX_stripClusterFun {n : ℕ} (c : StripConfig n) :
    mixedPartialX (fun x => stripClusterFun { c with x := x }) c.x =
      (2 : ℝ) ^ n * passageProb c :=
  (hasMixedPartialX_stripClusterFun c).eval c.x

/-- Mixed horizontal partial derivative of `stripResidualFun` vanishes identically. -/
theorem mixedPartialX_stripResidualFun {n : ℕ} (c : StripConfig n) :
    mixedPartialX (fun x => stripResidualFun { c with x := x }) c.x = 0 := by
  have heq : (fun x => stripResidualFun { c with x := x }) =
      fun x => stripClusterFun { c with x := x } -
        (2 : ℝ) ^ n * gaussianCDF c.corrMatrix
          (fun j => √2 * ({ c with x := x } : StripConfig n).chi j) := by
    ext x
    have h := stripClusterFun_eq_add_stripResidualFun { c with x := x }
    have hc : ({ c with x := x } : StripConfig n).corrMatrix = c.corrMatrix := rfl
    rw [hc] at h; linarith
  rw [heq]
  simpa using ((hasMixedPartialX_stripClusterFun c).sub
    ((hasMixedPartialX_gaussianCDF_chi c).const_mul ((2 : ℝ) ^ n))).eval c.x

/-- Differentiation of a weighted passage-probability integral with respect to a single
horizontal coordinate `x k`, pinning the `k`-th interfacial crossing variable at `s₀`. -/
theorem hasDerivAt_orthantWeight_updateX {m : ℕ} (c : StripConfig (m + 1)) (k : Fin (m + 1))
    (a b : ℝ) {w : (Fin m → ℝ) → ℝ} (hw_meas : Measurable w)
    {M : ℝ} (hM : 0 ≤ M) (hw_bound : ∀ u' : Fin m → ℝ, |w u'| ≤ M) (s₀ : ℝ) :
    HasDerivAt
      (fun s => ∫ u : Fin (m + 1) → ℝ,
        passageProb { c with x := u } *
          (a * (Set.Iic s).indicator (fun _ => (1 : ℝ)) (u k) + b) *
          w (u ∘ k.succAbove))
      (a * ∫ u' : Fin m → ℝ, passageProb { c with x := k.insertNth s₀ u' } * w u') s₀ := by
  obtain ⟨C, hC, α, hα, hbound⟩ := exists_gaussian_bound_passageProb c
  have hcont := continuous_passageProb_x c
  have hdom_1d : Integrable (fun t : ℝ => Real.exp (-α * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq hα
  have hdom_m : Integrable (fun u' : Fin m → ℝ => ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2)) volume :=
    Integrable.fintype_prod fun _ => hdom_1d
  have hins_cont1 : ∀ u' : Fin m → ℝ,
      Continuous (fun t : ℝ => k.insertNth (α := fun _ => ℝ) t u') := fun _ =>
    continuous_pi fun j => by
      by_cases hjk : j = k
      · subst hjk; simpa using continuous_id'
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
        simpa using continuous_const
  have hins_cont2 : ∀ t : ℝ,
      Continuous (fun u' : Fin m → ℝ => k.insertNth (α := fun _ => ℝ) t u') := fun _ =>
    continuous_pi fun j => by
      by_cases hjk : j = k
      · subst hjk; simpa using continuous_const
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
        simpa using continuous_apply i
  let H : ℝ → ℝ := fun t =>
    ∫ u' : Fin m → ℝ, passageProb { c with x := k.insertNth (α := fun _ => ℝ) t u' } * w u'
  have hgw_bound : ∀ (t : ℝ) (u' : Fin m → ℝ),
      |passageProb { c with x := k.insertNth (α := fun _ => ℝ) t u' } * w u'| ≤
        (C * M * Real.exp (-α * t ^ 2)) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := fun t u' => by
    rw [abs_mul]
    have hb := hbound (k.insertNth (α := fun _ => ℝ) t u')
    rw [Fin.prod_univ_succAbove _ k, k.insertNth_apply_same] at hb
    have hsucc :
        (∏ i : Fin m,
          Real.exp (-α * (k.insertNth (α := fun _ => ℝ) t u' (k.succAbove i)) ^ 2)) =
        ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) :=
      Finset.prod_congr rfl fun i _ => by rw [k.insertNth_apply_succAbove]
    rw [hsucc] at hb
    calc |passageProb { c with x := k.insertNth (α := fun _ => ℝ) t u' }| * |w u'|
        ≤ (C * (Real.exp (-α * t ^ 2) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2))) * M :=
          mul_le_mul hb (hw_bound u') (abs_nonneg _)
            (mul_nonneg hC (mul_nonneg (Real.exp_pos _).le
              (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)))
      _ = (C * M * Real.exp (-α * t ^ 2)) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := by ring
  have hH_cont : Continuous H := by
    refine continuous_of_dominated
      (bound := fun u' => (C * M) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2))
      (fun t => ((hcont.comp (hins_cont2 t)).measurable.mul hw_meas).aestronglyMeasurable)
      (fun t => ae_of_all _ fun u' => ?_) (hdom_m.const_mul (C * M))
      (ae_of_all _ fun u' => (hcont.comp (hins_cont1 u')).mul continuous_const)
    rw [Real.norm_eq_abs]
    have hexp1 : Real.exp (-α * t ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
    exact (hgw_bound t u').trans (mul_le_mul_of_nonneg_right
      (by nlinarith [mul_nonneg hC hM])
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
  have hH_int : Integrable H volume := by
    let Im : ℝ := ∫ u' : Fin m → ℝ, ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2)
    refine (hdom_1d.const_mul (C * M * Im)).mono' hH_cont.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    have hint_t : Integrable (fun u' : Fin m → ℝ =>
        passageProb { c with x := k.insertNth (α := fun _ => ℝ) t u' } * w u') volume :=
      (hdom_m.const_mul (C * M * Real.exp (-α * t ^ 2))).mono'
        ((hcont.comp (hins_cont2 t)).measurable.mul hw_meas).aestronglyMeasurable
        (ae_of_all _ fun u' => by rw [Real.norm_eq_abs]; exact hgw_bound t u')
    calc ‖H t‖
        ≤ ∫ u' : Fin m → ℝ,
            ‖passageProb { c with x := k.insertNth (α := fun _ => ℝ) t u' } * w u'‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u' : Fin m → ℝ,
            (C * M * Real.exp (-α * t ^ 2)) * ∏ i : Fin m, Real.exp (-α * (u' i) ^ 2) := by
          refine integral_mono hint_t.norm (hdom_m.const_mul _) fun u' => ?_
          rw [Real.norm_eq_abs]; exact hgw_bound t u'
      _ = (C * M * Im) * Real.exp (-α * t ^ 2) := by rw [integral_const_mul]; dsimp [Im]; ring
  have hfun_eq : (fun s => ∫ u : Fin (m + 1) → ℝ,
        passageProb { c with x := u } *
          (a * (Set.Iic s).indicator (fun _ => (1 : ℝ)) (u k) + b) *
          w (u ∘ k.succAbove)) =
      fun s => a * (∫ t in Set.Iic s, H t) + b * ∫ t : ℝ, H t := by
    ext s
    let K : ℝ := |a| + |b|
    have hK : 0 ≤ K := add_nonneg (abs_nonneg a) (abs_nonneg b)
    have hf_int : Integrable (fun u : Fin (m + 1) → ℝ =>
        passageProb { c with x := u } *
          (a * (Set.Iic s).indicator (fun _ => (1 : ℝ)) (u k) + b) *
          w (u ∘ k.succAbove)) volume := by
      refine ((Integrable.fintype_prod fun _ : Fin (m + 1) => hdom_1d).const_mul
        (C * K * M)).mono' ?_ (ae_of_all _ fun u => ?_)
      · refine (hcont.measurable.mul ((measurable_const.mul (measurable_const.indicator
          (measurableSet_Iic.preimage (measurable_pi_apply k)))).add measurable_const) |>.mul
          (hw_meas.comp (measurable_pi_iff.mpr fun _ =>
            measurable_pi_apply _))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hab_le : |a * (Set.Iic s).indicator (fun _ => (1 : ℝ)) (u k) + b| ≤ K := by
          by_cases hu : u k ≤ s
          · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hu), mul_one]; exact abs_add_le a b
          · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hu), mul_zero, zero_add]
            exact le_add_of_nonneg_left (abs_nonneg a)
        calc |passageProb { c with x := u }| * |a * _ + b| * |w (u ∘ k.succAbove)|
            ≤ (C * ∏ j : Fin (m + 1), Real.exp (-α * (u j) ^ 2)) * K * M :=
              mul_le_mul (mul_le_mul (hbound u) hab_le (abs_nonneg _)
                (mul_nonneg hC (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)))
                (hw_bound _) (abs_nonneg _)
                (mul_nonneg (mul_nonneg hC (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)) hK)
          _ = (C * K * M) * ∏ j : Fin (m + 1), Real.exp (-α * (u j) ^ 2) := by ring
    have hprod_int : Integrable (fun z : ℝ × (Fin m → ℝ) =>
        passageProb { c with x := k.insertNth (α := fun _ => ℝ) z.1 z.2 } *
          (a * (Set.Iic s).indicator (fun _ => (1 : ℝ))
            ((k.insertNth (α := fun _ => ℝ) z.1 z.2) k) + b) *
          w ((k.insertNth (α := fun _ => ℝ) z.1 z.2) ∘ k.succAbove)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrable_pi_insertNth_iff k _).mpr hf_int
    rw [integral_pi_insertNth k, Measure.volume_eq_prod, integral_prod _ hprod_int]
    have hinner : ∀ t : ℝ,
        (∫ u' : Fin m → ℝ, passageProb { c with x := k.insertNth (α := fun _ => ℝ) t u' } *
          (a * (Set.Iic s).indicator (fun _ => (1 : ℝ))
            ((k.insertNth (α := fun _ => ℝ) t u') k) + b) *
          w ((k.insertNth (α := fun _ => ℝ) t u') ∘ k.succAbove)) =
        a * (Set.Iic s).indicator H t + b * H t := fun t => by
      have hcomp : ∀ u' : Fin m → ℝ,
          (k.insertNth (α := fun _ => ℝ) t u') ∘ k.succAbove = u' := fun u' => by
        ext i; simp
      simp_rw [k.insertNth_apply_same, hcomp]
      have hpull : (fun u' : Fin m → ℝ =>
            passageProb { c with x := k.insertNth (α := fun _ => ℝ) t u' } *
            (a * (Set.Iic s).indicator (fun _ => (1 : ℝ)) t + b) * w u') =
          fun u' => (a * (Set.Iic s).indicator (fun _ => (1 : ℝ)) t + b) *
            (passageProb { c with x := k.insertNth (α := fun _ => ℝ) t u' } * w u') := by
        ext u'; ring
      rw [hpull, integral_const_mul]
      by_cases ht : t ≤ s
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), Set.indicator_of_mem (Set.mem_Iic.mpr ht)]
        dsimp [H]; ring
      · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp ht),
          Set.indicator_of_notMem (mt Set.mem_Iic.mp ht)]
        dsimp [H]; ring
    simp_rw [hinner]
    rw [integral_add ((hH_int.indicator measurableSet_Iic).const_mul a) (hH_int.const_mul b),
      integral_const_mul, integral_const_mul, integral_indicator measurableSet_Iic]
  rw [hfun_eq]
  simpa using ((hasDerivAt_integral_Iic hH_cont hH_int s₀).const_mul a).add_const (b * ∫ t : ℝ, H t)

/-- Single-coordinate horizontal partial derivative of `stripClusterFun`: differentiating with
respect to `x k` pins the `k`-th crossing coordinate at `c.x k` and integrates the remaining
`m` sign indicators against `passageProb`. -/
theorem hasDerivAt_stripClusterFun_updateX {m : ℕ} (c : StripConfig (m + 1)) (k : Fin (m + 1)) :
    HasDerivAt (fun s => stripClusterFun (c.updateX k s))
      (2 * ∫ u' : Fin m → ℝ,
        passageProb { c with x := k.insertNth (c.x k) u' } *
          ∏ i : Fin m, if u' i ≤ c.x (k.succAbove i) then (1 : ℝ) else -1)
      (c.x k) := by
  let w : (Fin m → ℝ) → ℝ := fun u' =>
    ∏ i : Fin m, if u' i ≤ c.x (k.succAbove i) then (1 : ℝ) else -1
  have hw_meas : Measurable w := Finset.measurable_prod _ fun i _ =>
    Measurable.ite (measurableSet_Iic.preimage (measurable_pi_apply i))
      measurable_const measurable_const
  have hw_bound : ∀ u' : Fin m → ℝ, |w u'| ≤ 1 := fun u' => by
    dsimp [w]; rw [Finset.abs_prod]
    calc (∏ i : Fin m, |if u' i ≤ c.x (k.succAbove i) then (1 : ℝ) else -1|)
        ≤ ∏ _i : Fin m, (1 : ℝ) := by
          gcongr with i; split_ifs <;> norm_num
      _ = 1 := by simp
  have hd := hasDerivAt_orthantWeight_updateX c k 2 (-1) hw_meas zero_le_one hw_bound (c.x k)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [stripClusterFun_eq_integral_passageProb (c.updateX k s)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change passageProb { c with x := u } *
      (∏ j : Fin (m + 1), if u j ≤ (c.updateX k s).x j then (1 : ℝ) else -1) =
    passageProb { c with x := u } *
      (2 * (Set.Iic s).indicator (fun _ => (1 : ℝ)) (u k) + -1) * w (u ∘ k.succAbove)
  rw [Fin.prod_univ_succAbove _ k]
  simp only [StripConfig.updateX_x, Function.update_self,
    Function.update_of_ne (Fin.succAbove_ne k _)]
  have hk_eq : (if u k ≤ s then (1 : ℝ) else -1) =
      2 * (Set.Iic s).indicator (fun _ => (1 : ℝ)) (u k) + (-1) := by
    by_cases hu : u k ≤ s
    · simp only [hu, ↓reduceIte]; rw [Set.indicator_of_mem (Set.mem_Iic.mpr hu)]; ring
    · simp only [hu, ↓reduceIte]; rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp hu)]; ring
  rw [hk_eq]; dsimp [w]; ring

/-- Evaluation form of `hasDerivAt_stripClusterFun_updateX` via `deriv`. -/
theorem deriv_stripClusterFun_updateX {m : ℕ} (c : StripConfig (m + 1)) (k : Fin (m + 1)) :
    deriv (fun s => stripClusterFun (c.updateX k s)) (c.x k) =
      2 * ∫ u' : Fin m → ℝ,
        passageProb { c with x := k.insertNth (c.x k) u' } *
          ∏ i : Fin m, if u' i ≤ c.x (k.succAbove i) then (1 : ℝ) else -1 :=
  (hasDerivAt_stripClusterFun_updateX c k).deriv

end Papers.arxiv_2104_05073
