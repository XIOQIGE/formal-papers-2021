module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Bojana Purtić, and Miodrag
   Mateljević, "Schwarz-Pick Lemma for Harmonic and Hyperbolic Harmonic Functions",
   arXiv:2111.02618 (v1), https://arxiv.org/abs/2111.02618. Original paper copyright (c) 2021 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperbolicHarmonic.GeneralizedPoisson
public import TauCeti.Analysis.SpecialFunctions.Artanh

import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Sharp Radial Derivative and Distortion Estimates for Bounded Harmonic Maps on $\mathbb{B}^3$

Three-dimensional harmonic gradient, radial-derivative, and hyperbolic distortion estimates on the
Euclidean unit ball $\mathbb{B}^3$:

* **Origin and inscribed-ball bounds (`n = 3`)**: sharp origin bound
  `‖gradient u 0‖ ≤ (3 / 2) * (1 - u 0 ^ 2)`, its `(-M, M)` rescaling, and the inscribed-ball
  bound `‖gradient u x‖ ≤ (3 / 2) * (1 - u x ^ 2) / (1 - ‖x‖)`.
* **Two-sided radial derivative bounds on `𝔹³`**: sharp estimate
  `((-3 - ‖x‖ * u x) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2) ≤ radialDeriv u x ≤
    ((3 - ‖x‖ * u x) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2)` and modulus corollaries.
* **Radial integration distortion bound on `𝔹³`**:
  `|u x| ≤ tanh ((3 / 2) * log ((1 + ‖x‖) / (1 - ‖x‖)) + artanh |u 0| + (‖x‖ - artanh ‖x‖) / 2)`.

## Main declarations

* `radialDeriv`, `hasDerivAt_comp_smul_eq_radialDeriv`.
* `norm_gradient_zero_le_of_harmonicOnNhd_three`,
  `norm_gradient_zero_le_of_harmonicOnNhd_three_Ioo`,
  `norm_gradient_le_of_harmonicOnNhd_three`.
* `poissonGradMultiplier`, `one_sub_norm_sq_mul_inner_gradient_genPoissonIntegral_three`,
  `genPoissonCapExtremal_smul_three`.
* `radialDeriv_genPoissonIntegral_three_le`, `radialDeriv_bounds_of_harmonicOnNhd_three`,
  `abs_radialDeriv_le_of_harmonicOnNhd_three`, `abs_radialDeriv_le_two_mul_of_harmonicOnNhd_three`.
* `abs_le_tanh_hyperbolicDist_of_harmonicOnNhd_three`,
  `abs_le_tanh_hyperbolicDist_of_zero_of_harmonicOnNhd_three`.

## Source correspondence

* `main.tex` (`arXiv:2111.02618v1`):
  - Section 2 (`\label{cor11}`, harmonic `n = 3` case, lines 472–495):
    `norm_gradient_zero_le_of_harmonicOnNhd_three`, `norm_gradient_le_of_harmonicOnNhd_three`.
  - Section 2 (`\label{Thyp3}`, lines 572–576): `radialDeriv_bounds_of_harmonicOnNhd_three`,
    `radialDeriv_le_of_harmonicOnNhd_three`, `le_radialDeriv_of_harmonicOnNhd_three`,
    `abs_radialDeriv_le_of_harmonicOnNhd_three`,
    `abs_radialDeriv_le_two_mul_of_harmonicOnNhd_three`.
  - Derived radial-integration distortion corollaries (from `\label{Thyp3}`):
    `abs_le_tanh_hyperbolicDist_of_harmonicOnNhd_three`,
    `abs_le_tanh_hyperbolicDist_of_zero_of_harmonicOnNhd_three`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_02618

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "μ₃" => TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

/-! ### Section 1: Radial Derivative `radialDeriv` -/

section RadialDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Radial derivative $D_r u(x) = \langle \nabla u(x), x / \|x\| \rangle$ of `u : E → ℝ` at `x`,
which evaluates to `0` at `x = 0`. -/
def radialDeriv (u : E → ℝ) (x : E) : ℝ :=
  ⟪gradient u x, ‖x‖⁻¹ • x⟫

/-- Definitional unfolding of `radialDeriv`. -/
theorem radialDeriv_def (u : E → ℝ) (x : E) :
    radialDeriv u x = ⟪gradient u x, ‖x‖⁻¹ • x⟫ :=
  rfl

/-- At the origin, `radialDeriv u 0 = 0`. -/
@[simp, grind =]
theorem radialDeriv_zero (u : E → ℝ) : radialDeriv u 0 = 0 := by
  simp [radialDeriv_def]

/-- `radialDeriv u x` agrees with `fderiv ℝ u x (‖x‖⁻¹ • x)`. -/
theorem radialDeriv_eq_fderiv (u : E → ℝ) (x : E) :
    radialDeriv u x = fderiv ℝ u x (‖x‖⁻¹ • x) := by
  rw [radialDeriv_def, gradient, toDual_symm_apply]

/-- Pointwise bound `|radialDeriv u x| ≤ ‖gradient u x‖` by Cauchy–Schwarz. -/
theorem abs_radialDeriv_le_norm_gradient (u : E → ℝ) (x : E) :
    |radialDeriv u x| ≤ ‖gradient u x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [radialDeriv_def]
    have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    calc |⟪gradient u x, ‖x‖⁻¹ • x⟫|
        ≤ ‖gradient u x‖ * ‖‖x‖⁻¹ • x‖ := abs_real_inner_le_norm _ _
      _ = ‖gradient u x‖ := by rw [hunit, mul_one]

/-- Negation reverses the sign of `radialDeriv` at points of differentiability. -/
theorem radialDeriv_neg {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) :
    radialDeriv (-u) x = -radialDeriv u x := by
  rw [radialDeriv_eq_fderiv (-u) x, radialDeriv_eq_fderiv u x, (hu.hasFDerivAt.neg).fderiv,
    neg_apply]

/-- Derivative along a ray `t ↦ u (t • e)` for `0 < t` and `‖e‖ = 1`. -/
theorem hasDerivAt_comp_smul_eq_radialDeriv {u : E → ℝ} {e : E} (he : ‖e‖ = 1) {t : ℝ}
    (ht : 0 < t) (hu : DifferentiableAt ℝ u (t • e)) :
    HasDerivAt (fun s : ℝ ↦ u (s • e)) (radialDeriv u (t • e)) t := by
  have hray : HasDerivAt (fun s : ℝ ↦ s • e) e t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const e
  have hunit : ‖t • e‖⁻¹ • (t • e) = e := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, he, mul_one, inv_smul_smul₀ ht.ne']
  rw [radialDeriv_eq_fderiv u (t • e), hunit]
  exact hu.hasFDerivAt.comp_hasDerivAt t hray

end RadialDeriv

/-! ### Section 2: Three-Dimensional Harmonic Origin and Inscribed-Ball Bounds -/

section OriginBoundThree

/-- In dimension `3` at `β = 3 / 2`, `genPoissonOriginGradBound 3 γ (3 / 2) = (3 / 2) * sin γ ^ 2`.
-/
theorem genPoissonOriginGradBound_three_eq (γ : ℝ) :
    genPoissonOriginGradBound 3 γ (3 / 2) = (3 / 2) * Real.sin γ ^ 2 := by
  rw [genPoissonOriginGradBound_eq_unitSphereAreaRatio (by decide : 2 ≤ 3),
    unitSphereAreaRatio_three]
  norm_num

/-- Closed-form evaluation of `genPoissonOriginGradBound 3 (sphericalCapAngle 3 a) (3 / 2)`
for `a ∈ [-1, 1]`: it equals `(3 / 2) * (1 - a ^ 2)` with equality. -/
theorem genPoissonOriginGradBound_sphericalCapAngle_three {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    genPoissonOriginGradBound 3 (sphericalCapAngle 3 a) (3 / 2) = (3 / 2) * (1 - a ^ 2) := by
  rw [genPoissonOriginGradBound_three_eq, sin_sq_sphericalCapAngle_three ha]

/-- Sharp origin gradient bound for classical harmonic Poisson integrals (`α = 1, β = 3 / 2`) on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_gradient_genPoissonIntegral_zero_three_le {f : S² → ℝ}
    (hf : AEStronglyMeasurable f μ₃) (hbdd : ∀ y, f y ∈ Icc (-1 : ℝ) 1) :
    ‖gradient (genPoissonIntegral 1 (3 / 2) f) 0‖ ≤
      (3 / 2) * (1 - (genPoissonIntegral 1 (3 / 2) f 0) ^ 2) := by
  have ha := genPoissonIntegral_zero_mem_Icc (by simp) 1 (3 / 2) hf hbdd
  have hle := norm_gradient_genPoissonIntegral_zero_euclideanSpace_le (by decide : 2 ≤ 3) 1
    (by norm_num : (0 : ℝ) ≤ 3 / 2) hf hbdd
  rwa [genPoissonOriginGradBound_sphericalCapAngle_three ha] at hle

/-- Supremum attainment (`IsGreatest`) for the origin gradient norm of harmonic Poisson integrals
on `EuclideanSpace ℝ (Fin 3)` with prescribed origin value `a ∈ [-1, 1]`. -/
theorem isGreatest_norm_gradient_genPoissonIntegral_zero_three {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) :
    IsGreatest
      ((fun f : S² → ℝ ↦ ‖gradient (genPoissonIntegral 1 (3 / 2) f) 0‖) ''
        {f | Measurable f ∧ (∀ y, f y ∈ Icc (-1 : ℝ) 1) ∧
          genPoissonIntegral 1 (3 / 2) f 0 = a})
      ((3 / 2) * (1 - a ^ 2)) := by
  have h := isGreatest_norm_gradient_genPoissonIntegral_zero (E := E₃) (by simp) 1
    (by norm_num : (0 : ℝ) ≤ 3 / 2) ha
  simpa only [finrank_euclideanSpace_fin,
    genPoissonOriginGradBound_sphericalCapAngle_three ha] using h

private lemma ballPoissonIntegral_eq_genPoissonIntegral {n : ℕ} (hn : 1 ≤ n)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    TauCeti.ballPoissonIntegral g x = genPoissonIntegral 1 ((n : ℝ) / 2) g x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have htot_pos : 0 < (n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    mul_pos (Nat.cast_pos.mpr hn) (TauCeti.volume_real_unitBall_pos n)
  have hmeas_univ :
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
        ENNReal.ofReal ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, Measure.real_def,
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hinv_toReal :
      (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ)⁻¹).toReal =
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
    rw [hmeas_univ, ENNReal.toReal_inv, ENNReal.toReal_ofReal htot_pos.le]
  rw [genPoissonIntegral_def, TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
    smul_eq_mul, hinv_toReal, TauCeti.ballPoissonIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere y
  have hxy_pos : 0 < ‖x - (y : EuclideanSpace ℝ (Fin n))‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by rw [h, hy] at hx1; exact hx1))
  have hrpow : ‖x - (y : EuclideanSpace ℝ (Fin n))‖ ^ (2 * ((n : ℝ) / 2)) =
      ‖x - (y : EuclideanSpace ℝ (Fin n))‖ ^ n := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  rw [TauCeti.ballPoissonKernel_def, genPoissonKernel_def, Real.rpow_one, hrpow]
  field_simp [htot_pos.ne', (pow_pos hxy_pos n).ne']

private lemma eqOn_genPoissonIntegral_comp_smul {n : ℕ} (hn : 1 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd u (ball 0 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    EqOn (fun x ↦ u (ρ • x))
      (genPoissonIntegral 1 ((n : ℝ) / 2)
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ u (ρ • (y : EuclideanSpace ℝ (Fin n)))))
      (ball 0 1) := by
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u (ρ • x)
  have hv_harm : HarmonicOnNhd v (ball 0 (1 / ρ)) := by
    have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ ρ • x) ⁻¹' ball 0 1 = ball 0 (1 / ρ) := by
      ext x
      simp only [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le]
      exact ⟨fun h ↦ (lt_div_iff₀' hρ0).mpr h, fun h ↦ (lt_div_iff₀' hρ0).mp h⟩
    rw [← hpre]
    exact (TauCeti.harmonicOnNhd_comp_smul_right_iff ρ hρ0.ne').mpr hu
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ball 0 (1 / ρ) :=
    closedBall_subset_ball ((one_lt_div hρ0).mpr hρ1)
  have hv_cont : ContinuousOn v (closedBall 0 1) := fun x hx ↦
    (hv_harm x (hsub hx)).1.continuousAt.continuousWithinAt
  have heq := TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd (by omega) hv_cont
    (hv_harm.mono (ball_subset_closedBall.trans hsub))
  exact fun x hx ↦ (heq hx).trans (ballPoissonIntegral_eq_genPoissonIntegral hn hx)

private lemma gradient_comp_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : E → ℝ} (ρ : ℝ) {x : E} (hu : DifferentiableAt ℝ u (ρ • x)) :
    gradient (fun z ↦ u (ρ • z)) x = ρ • gradient u (ρ • x) := by
  have hgrad : HasGradientAt (fun z ↦ u (ρ • z)) (ρ • gradient u (ρ • x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hu.hasGradientAt.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul ρ)).congr_fderiv
      (by ext w; simp)
  exact hgrad.gradient

/-- Rescaled sphere-trace helper packaging Poisson representation and gradient scaling on `𝔹³`. -/
private lemma exists_genPoissonIntegral_approx_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρx : ‖x‖ < ρ) (hρ1 : ρ < 1) :
    ∃ g : S² → ℝ, Continuous g ∧ (∀ y, g y ∈ Icc (-1 : ℝ) 1) ∧
      genPoissonIntegral 1 (3 / 2) g 0 = u 0 ∧
      genPoissonIntegral 1 (3 / 2) g (ρ⁻¹ • x) = u x ∧
      gradient (genPoissonIntegral 1 (3 / 2) g) (ρ⁻¹ • x) = ρ • gradient u x := by
  let v : E₃ → ℝ := fun z ↦ u (ρ • z)
  let g : S² → ℝ := fun y ↦ v y
  set z := ρ⁻¹ • x
  have hz : z ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le]
    exact (inv_mul_lt_iff₀ hρ0).mpr (by linarith)
  have heq : EqOn v (genPoissonIntegral 1 (3 / 2) g) (ball 0 1) := by
    simpa [v, g] using eqOn_genPoissonIntegral_comp_smul (by decide : 1 ≤ 3) hu hρ0 hρ1
  have hg_cont : Continuous g := by
    refine ContinuousOn.comp_continuous (s := ball 0 1)
      (fun y hy ↦ (hu y hy).1.continuousAt.continuousWithinAt) (by fun_prop) fun y ↦ ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere, mul_one]
    exact hρ1
  have hg_bdd : ∀ y, g y ∈ Icc (-1 : ℝ) 1 := fun y ↦ by
    refine Ioo_subset_Icc_self (hbdd _ ?_)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ0.le, norm_eq_of_mem_sphere, mul_one]
    exact hρ1
  have hrz : ρ • z = x := smul_inv_smul₀ hρ0.ne' x
  have hfev : v =ᶠ[𝓝 z] genPoissonIntegral 1 (3 / 2) g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) heq
  have hdiff_x : DifferentiableAt ℝ u x := (hu x hx).1.differentiableAt (by decide)
  refine ⟨g, hg_cont, hg_bdd, ?_, ?_, ?_⟩
  · simpa [v] using (heq (mem_ball_self one_pos)).symm
  · simpa [v, hrz] using (heq hz).symm
  · have hg1 : gradient (genPoissonIntegral 1 (3 / 2) g) z = gradient v z := by
      simp only [gradient, hfev.fderiv_eq]
    rw [hg1]
    dsimp only [v]
    rw [gradient_comp_smul ρ (hrz.symm ▸ hdiff_x), hrz]

/-- Sharp origin gradient bound for harmonic maps `u : 𝔹³ → (-1, 1)` on `Metric.ball 0 1`:
`‖gradient u 0‖ ≤ (3 / 2) * (1 - u 0 ^ 2)`. -/
theorem norm_gradient_zero_le_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ x ∈ ball (0 : E₃) 1, u x ∈ Ioo (-1 : ℝ) 1) :
    ‖gradient u 0‖ ≤ (3 / 2) * (1 - u 0 ^ 2) := by
  have hev : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ * ‖gradient u 0‖ ≤ (3 / 2) * (1 - u 0 ^ 2) := by
    filter_upwards [Ioo_mem_nhdsLT one_pos] with ρ ⟨hρ0, hρ1⟩
    obtain ⟨g, hg_cont, hg_bdd, hg0, -, hgrad⟩ :=
      exists_genPoissonIntegral_approx_three hu hbdd (mem_ball_self one_pos) hρ0
        (by simpa using hρ0) hρ1
    have hle := norm_gradient_genPoissonIntegral_zero_three_le hg_cont.aestronglyMeasurable hg_bdd
    rw [smul_zero] at hgrad
    rwa [hgrad, norm_smul, Real.norm_of_nonneg hρ0.le, hg0] at hle
  have hlim : Tendsto (fun ρ : ℝ ↦ ρ * ‖gradient u 0‖) (𝓝[<] 1) (𝓝 (1 * ‖gradient u 0‖)) :=
    ((continuousAt_id.mul continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
  simpa only [one_mul] using le_of_tendsto hlim hev

/-- Rescaled origin gradient bound for harmonic maps `u : 𝔹³ → (-M, M)` (`0 < M`):
`‖gradient u 0‖ ≤ (3 / 2) * (M ^ 2 - u 0 ^ 2) / M`. -/
theorem norm_gradient_zero_le_of_harmonicOnNhd_three_Ioo {M : ℝ} (hM : 0 < M)
    {u : E₃ → ℝ} (hu : HarmonicOnNhd u (ball 0 1))
    (hbdd : ∀ x ∈ ball (0 : E₃) 1, u x ∈ Ioo (-M) M) :
    ‖gradient u 0‖ ≤ (3 / 2) * (M ^ 2 - u 0 ^ 2) / M := by
  let w : E₃ → ℝ := M⁻¹ • u
  have hw_bdd : ∀ x ∈ ball (0 : E₃) 1, w x ∈ Ioo (-1 : ℝ) 1 := fun x hx ↦
    ⟨by dsimp only [w, Pi.smul_apply, smul_eq_mul]
        rw [← inv_mul_cancel₀ hM.ne', neg_mul_eq_mul_neg]
        exact mul_lt_mul_of_pos_left (hbdd x hx).1 (inv_pos.mpr hM),
     by dsimp only [w, Pi.smul_apply, smul_eq_mul]
        rw [← inv_mul_cancel₀ hM.ne']
        exact mul_lt_mul_of_pos_left (hbdd x hx).2 (inv_pos.mpr hM)⟩
  have hdiff0 : DifferentiableAt ℝ u 0 :=
    (hu 0 (mem_ball_self one_pos)).1.differentiableAt (by decide)
  have hgw : gradient w 0 = M⁻¹ • gradient u 0 := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (hdiff0.hasGradientAt.hasFDerivAt.const_smul M⁻¹).congr_fderiv (by ext v; simp)
  have hle := norm_gradient_zero_le_of_harmonicOnNhd_three (hu.const_smul (c := M⁻¹)) hw_bdd
  change ‖gradient w 0‖ ≤ (3 / 2) * (1 - w 0 ^ 2) at hle
  rw [hgw, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hM.le
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at hmul
  exact hmul.trans_eq (by dsimp only [w, Pi.smul_apply, smul_eq_mul]; field_simp [hM.ne'])

/-- Inscribed-ball gradient bound for harmonic maps `u : 𝔹³ → (-1, 1)` at `x ∈ 𝔹³`:
`‖gradient u x‖ ≤ (3 / 2) * (1 - u x ^ 2) / (1 - ‖x‖)`. -/
theorem norm_gradient_le_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    ‖gradient u x‖ ≤ (3 / 2) * (1 - u x ^ 2) / (1 - ‖x‖) := by
  have h1r : 0 < 1 - ‖x‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  have hsub : ball x (1 - ‖x‖) ⊆ ball 0 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hd : ‖z - x‖ < 1 - ‖x‖ := mem_ball.mp hz
    have htri : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by simpa only [add_sub_cancel] using norm_add_le x (z - x)
    linarith
  let g : E₃ → ℝ := fun y ↦ u (x + (1 - ‖x‖) • y)
  have hg_harm : HarmonicOnNhd g (ball 0 1) :=
    (TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff x h1r).mpr (hu.mono hsub)
  have hg_bdd : ∀ y ∈ ball (0 : E₃) 1, g y ∈ Ioo (-1 : ℝ) 1 := fun y hy ↦ by
    refine hbdd _ (hsub ?_)
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h1r.le]
    exact mul_lt_of_lt_one_right h1r (mem_ball_zero_iff.mp hy)
  have hdiff : DifferentiableAt ℝ u x := (hu x hx).1.differentiableAt (by decide)
  have hgrad_g : gradient g 0 = (1 - ‖x‖) • gradient u x := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd_aff : HasFDerivAt (fun y : E₃ ↦ x + (1 - ‖x‖) • y)
        ((1 - ‖x‖) • ContinuousLinearMap.id ℝ E₃) 0 :=
      ((hasFDerivAt_const x (0 : E₃)).add ((hasFDerivAt_id (0 : E₃)).const_smul (1 - ‖x‖)))
        |>.congr_fderiv (by ext w; simp)
    have hd_u : HasFDerivAt u (toDual ℝ E₃ (gradient u x)) (x + (1 - ‖x‖) • (0 : E₃)) := by
      simpa only [smul_zero, add_zero] using hdiff.hasGradientAt.hasFDerivAt
    exact (hd_u.comp 0 hd_aff).congr_fderiv (by ext w; simp)
  have h0 := norm_gradient_zero_le_of_harmonicOnNhd_three hg_harm hg_bdd
  rw [hgrad_g, norm_smul, Real.norm_of_nonneg h1r.le, show g 0 = u x by simp [g]] at h0
  exact (le_div_iff₀' h1r).mpr h0

end OriginBoundThree

/-! ### Section 3: Off-Center Poisson Derivative Formula and Axial Projection on $S^2$ -/

section OffCenterPoissonThree

/-- Mass-one property of `genPoissonKernel 1 (3 / 2)` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem integral_genPoissonKernel_one_three_halves {x : E₃} (hx : x ∈ ball 0 1) :
    ∫ y : S², genPoissonKernel 1 (3 / 2) x y ∂μ₃ = 1 := by
  have h := ballPoissonIntegral_eq_genPoissonIntegral (n := 3) (by decide)
    (g := fun _ ↦ (1 : ℝ)) hx
  rw [TauCeti.ballPoissonIntegral_const (by decide) (mem_ball_zero_iff.mp hx) 1] at h
  push_cast at h
  simpa only [genPoissonIntegral_def, mul_one] using h.symm

/-- Constant-data evaluation of `genPoissonIntegral 1 (3 / 2)` on `ball (0 : ℝ³) 1`. -/
theorem genPoissonIntegral_one_three_halves_const {x : E₃} (hx : x ∈ ball 0 1) (c : ℝ) :
    genPoissonIntegral 1 (3 / 2) (fun _ ↦ c) x = c := by
  rw [genPoissonIntegral_def, integral_mul_const, integral_genPoissonKernel_one_three_halves hx,
    one_mul]

/-- Multiplier `-2 * ⟪x, w⟫ - 3 * (1 - ‖x‖ ^ 2) * ⟪x - z, w⟫ / ‖x - z‖ ^ 2` appearing in
`(1 - ‖x‖ ^ 2) * ⟪gradient P[f] x, w⟫` for `P = genPoissonIntegral 1 (3 / 2)`. -/
def poissonGradMultiplier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x w z : E) : ℝ :=
  -2 * ⟪x, w⟫ - 3 * (1 - ‖x‖ ^ 2) * ⟪x - z, w⟫ / ‖x - z‖ ^ 2

/-- Definitional unfolding of `poissonGradMultiplier`. -/
theorem poissonGradMultiplier_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x w z : E) :
    poissonGradMultiplier x w z =
      -2 * ⟪x, w⟫ - 3 * (1 - ‖x‖ ^ 2) * ⟪x - z, w⟫ / ‖x - z‖ ^ 2 := rfl

private def kernelThreeFDeriv (x z : E₃) : E₃ →L[ℝ] ℝ :=
  ((1 - ‖x‖ ^ 2) * (-3 * (‖x - z‖ ^ 2) ^ (-(5 / 2 : ℝ)))) • innerSL ℝ (x - z) +
    (-2 * (‖x - z‖ ^ 2) ^ (-(3 / 2 : ℝ))) • innerSL ℝ x

private lemma continuous_kernelThreeFDeriv_on_sphere {x : E₃} (hx : x ∈ ball 0 1) :
    Continuous fun y : S² ↦ kernelThreeFDeriv x (y : E₃) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hne : ∀ y : S², ‖x - (y : E₃)‖ ^ 2 ≠ 0 := fun y ↦ by
    have hy : ‖(y : E₃)‖ = 1 := norm_eq_of_mem_sphere y
    have hle : 1 - ‖x‖ ≤ ‖x - (y : E₃)‖ := by
      simpa only [hy, norm_sub_rev] using norm_sub_norm_le (y : E₃) x
    exact (sq_pos_of_pos (by linarith)).ne'
  dsimp only [kernelThreeFDeriv]
  refine Continuous.add ?_ ?_
  · exact (continuous_const.mul (continuous_const.mul
      (((continuous_const.sub continuous_subtype_val).norm.pow 2).rpow_const
        fun y ↦ Or.inl (hne y)))).smul
      ((innerSL ℝ).continuous.comp (continuous_const.sub continuous_subtype_val))
  · exact (continuous_const.mul
      (((continuous_const.sub continuous_subtype_val).norm.pow 2).rpow_const
        fun y ↦ Or.inl (hne y))).smul continuous_const

private lemma hasFDerivAt_genPoissonKernel_three {x z : E₃} (hx : x ∈ ball 0 1) (hz : ‖z‖ = 1) :
    HasFDerivAt (fun u ↦ genPoissonKernel 1 (3 / 2) u z) (kernelThreeFDeriv x z) x := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hle : 1 - ‖x‖ ≤ ‖x - z‖ := by simpa only [hz, norm_sub_rev] using norm_sub_norm_le z x
  have hg2_pos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (by linarith)
  have hfun : (fun u : E₃ ↦ genPoissonKernel 1 (3 / 2) u z) =
      fun u ↦ (1 - ‖u‖ ^ 2) * (‖u - z‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    ext u
    rw [genPoissonKernel_def, Real.rpow_one, div_eq_mul_inv,
      Real.rpow_mul (norm_nonneg (u - z)), Real.rpow_two, ← Real.rpow_neg (sq_nonneg ‖u - z‖)]
  have hd0 : HasFDerivAt (fun u : E₃ ↦ ‖u‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id x).norm_sq
  have hd1 : HasFDerivAt (fun u : E₃ ↦ 1 - ‖u‖ ^ 2) (-(2 • innerSL ℝ x)) x :=
    ((hasFDerivAt_const (1 : ℝ) x).sub hd0).congr_fderiv (by ext w; simp)
  have hd2 : HasFDerivAt (fun u : E₃ ↦ ‖u - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_id x).sub_const z).norm_sq
  rw [hfun]
  refine (hd1.mul (hd2.rpow_const (Or.inl hg2_pos.ne'))).congr_fderiv ?_
  ext w
  simp only [kernelThreeFDeriv, add_apply, smul_apply, neg_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]
  ring

private lemma norm_kernelThreeFDeriv_le_of_ball {x₀ u z : E₃} (hx₀ : x₀ ∈ ball 0 1)
    (hu : u ∈ ball x₀ ((1 - ‖x₀‖) / 2)) (hz : ‖z‖ = 1) :
    ‖kernelThreeFDeriv u z‖ ≤
      3 * (((1 - ‖x₀‖) / 2) ^ 2) ^ (-(5 / 2 : ℝ)) * 2 +
        2 * (((1 - ‖x₀‖) / 2) ^ 2) ^ (-(3 / 2 : ℝ)) := by
  set δ := (1 - ‖x₀‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [mem_ball_zero_iff.mp hx₀]
  have hu_lt : ‖u‖ < 1 - δ := by
    have hdist : ‖u - x₀‖ < δ := mem_ball.mp hu
    have htri : ‖u‖ ≤ ‖x₀‖ + ‖u - x₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le x₀ (u - x₀)
    dsimp [δ] at htri hdist ⊢; linarith
  have hu1 : ‖u‖ ≤ 1 := by linarith
  have h1u : |1 - ‖u‖ ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [norm_nonneg u], by nlinarith⟩
  have huz_low : δ ≤ ‖u - z‖ := by
    have hle : 1 - ‖u‖ ≤ ‖u - z‖ := by simpa only [hz, norm_sub_rev] using norm_sub_norm_le z u
    linarith
  have huz_high : ‖u - z‖ ≤ 2 := (norm_sub_le u z).trans (by linarith)
  have hsq_le : δ ^ 2 ≤ ‖u - z‖ ^ 2 := pow_le_pow_left₀ hδ.le huz_low 2
  have hr5 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ) hsq_le (by norm_num : -(5 / 2 : ℝ) ≤ 0)
  have hr3 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ) hsq_le (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  dsimp only [kernelThreeFDeriv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    have h3r : 0 ≤ 3 * (‖u - z‖ ^ 2) ^ (-(5 / 2 : ℝ)) :=
      mul_nonneg zero_le_three (Real.rpow_nonneg (sq_nonneg _) _)
    have hmul1 : |1 - ‖u‖ ^ 2| * (3 * (‖u - z‖ ^ 2) ^ (-(5 / 2 : ℝ))) ≤
        3 * (δ ^ 2) ^ (-(5 / 2 : ℝ)) := by
      simpa only [one_mul] using
        mul_le_mul h1u (mul_le_mul_of_nonneg_left hr5 zero_le_three) h3r zero_le_one
    exact mul_le_mul hmul1 huz_high (norm_nonneg _)
      (mul_nonneg zero_le_three (Real.rpow_nonneg (sq_nonneg _) _))
  · rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    calc 2 * (‖u - z‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ‖u‖
        ≤ 2 * (δ ^ 2) ^ (-(3 / 2 : ℝ)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr3 zero_le_two) hu1 (norm_nonneg _)
            (mul_nonneg zero_le_two (Real.rpow_nonneg (sq_nonneg _) _))
      _ = 2 * (δ ^ 2) ^ (-(3 / 2 : ℝ)) := mul_one _

private lemma mul_kernelThreeFDeriv_apply {x z : E₃} (hx : x ∈ ball 0 1) (hz : ‖z‖ = 1) (w : E₃) :
    (1 - ‖x‖ ^ 2) * kernelThreeFDeriv x z w =
      poissonGradMultiplier x w z * genPoissonKernel 1 (3 / 2) x z := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hle : 1 - ‖x‖ ≤ ‖x - z‖ := by simpa only [hz, norm_sub_rev] using norm_sub_norm_le z x
  have hg2_pos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (by linarith)
  have hr5 : (‖x - z‖ ^ 2) ^ (-(5 / 2 : ℝ)) =
      (‖x - z‖ ^ 2) ^ (-(3 / 2 : ℝ)) * (‖x - z‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_neg_one (‖x - z‖ ^ 2), ← Real.rpow_add hg2_pos]; norm_num
  have hker : genPoissonKernel 1 (3 / 2) x z =
      (1 - ‖x‖ ^ 2) * (‖x - z‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [genPoissonKernel_def, Real.rpow_one, div_eq_mul_inv,
      Real.rpow_mul (norm_nonneg (x - z)), Real.rpow_two, ← Real.rpow_neg (sq_nonneg ‖x - z‖)]
  simp only [kernelThreeFDeriv, poissonGradMultiplier_def, hker, hr5,
    add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm]
  field_simp [hg2_pos.ne']
  ring

private lemma hasFDerivAt_genPoissonIntegral_one_three_halves {f : S² → ℝ}
    (hf : Integrable f μ₃) {x : E₃} (hx : x ∈ ball 0 1) :
    HasFDerivAt (genPoissonIntegral 1 (3 / 2) f)
      (∫ y : S², f y • kernelThreeFDeriv x (y : E₃) ∂μ₃) x := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  set δ := (1 - ‖x‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C : ℝ := 3 * (δ ^ 2) ^ (-(5 / 2 : ℝ)) * 2 + 2 * (δ ^ 2) ^ (-(3 / 2 : ℝ))
  have hs : ball x δ ∈ 𝓝 x := ball_mem_nhds x hδ
  have hsub : ball x δ ⊆ ball 0 1 := fun u hu ↦ by
    have hd : ‖u - x‖ < δ := mem_ball.mp hu
    have htri : ‖u‖ ≤ ‖x‖ + ‖u - x‖ := by
      simpa only [add_sub_cancel] using norm_add_le x (u - x)
    rw [mem_ball_zero_iff]; dsimp [δ] at hd; linarith
  have hdef : genPoissonIntegral 1 (3 / 2) f =
      fun u ↦ ∫ y : S², genPoissonKernel 1 (3 / 2) u (y : E₃) * f y ∂μ₃ := by
    ext u; exact genPoissonIntegral_def 1 (3 / 2) f u
  rw [hdef]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun u : E₃ ↦ fun y : S² ↦ genPoissonKernel 1 (3 / 2) u (y : E₃) * f y)
    (F' := fun u : E₃ ↦ fun y : S² ↦ f y • kernelThreeFDeriv u (y : E₃)) hs
    (Filter.eventually_of_mem hs fun u hu ↦
      (continuous_genPoissonKernel_on_sphere 1 (3 / 2) (hsub hu)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)
    (integrable_genPoissonKernel_mul 1 (3 / 2) hx hf)
    (hf.aestronglyMeasurable.smul (continuous_kernelThreeFDeriv_on_sphere hx).aestronglyMeasurable)
    (ae_of_all _ fun y u hu ↦ by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_kernelThreeFDeriv_le_of_ball hx hu (norm_eq_of_mem_sphere y)) (norm_nonneg (f y)))
    (hf.norm.const_mul C)
    (ae_of_all _ fun y u hu ↦
      ((hasFDerivAt_genPoissonKernel_three (hsub hu)
        (norm_eq_of_mem_sphere y)).mul_const (f y)).congr_fderiv
        (by ext w; simp))

/-- Exact off-center directional derivative formula for `genPoissonIntegral 1 (3 / 2) f` at
`x ∈ ball (0 : ℝ³) 1`. -/
theorem one_sub_norm_sq_mul_inner_gradient_genPoissonIntegral_three {f : S² → ℝ}
    (hf : Integrable f μ₃) {x : E₃} (hx : x ∈ ball 0 1) (w : E₃) :
    (1 - ‖x‖ ^ 2) * ⟪gradient (genPoissonIntegral 1 (3 / 2) f) x, w⟫ =
      ∫ y : S², poissonGradMultiplier x w (y : E₃) *
        genPoissonKernel 1 (3 / 2) x (y : E₃) * f y ∂μ₃ := by
  rw [gradient, toDual_symm_apply, (hasFDerivAt_genPoissonIntegral_one_three_halves hf hx).fderiv]
  set δ := (1 - ‖x‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [mem_ball_zero_iff.mp hx]
  let C : ℝ := 3 * (δ ^ 2) ^ (-(5 / 2 : ℝ)) * 2 + 2 * (δ ^ 2) ^ (-(3 / 2 : ℝ))
  have hK_int : Integrable (fun y : S² ↦ f y • kernelThreeFDeriv x (y : E₃)) μ₃ := by
    refine (hf.norm.const_mul C).mono'
      (hf.aestronglyMeasurable.smul
        (continuous_kernelThreeFDeriv_on_sphere hx).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_kernelThreeFDeriv_le_of_ball hx (mem_ball_self hδ) (norm_eq_of_mem_sphere y))
      (norm_nonneg (f y))
  let evw : (E₃ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  change (1 - ‖x‖ ^ 2) * evw (∫ y : S², f y • kernelThreeFDeriv x (y : E₃) ∂μ₃) = _
  rw [← evw.integral_comp_comm hK_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [evw, Function.comp_apply]
  rw [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
    ← mul_assoc, mul_comm (1 - ‖x‖ ^ 2) (f y), mul_assoc (f y),
    mul_kernelThreeFDeriv_apply hx (norm_eq_of_mem_sphere y) w, mul_comm (f y)]

/-- Mean-zero property of `poissonGradMultiplier x w · * genPoissonKernel 1 (3 / 2) x ·` on $S^2$.
-/
theorem integral_poissonGradMultiplier_mul_genPoissonKernel_three {x : E₃} (hx : x ∈ ball 0 1)
    (w : E₃) :
    ∫ y : S², poissonGradMultiplier x w (y : E₃) * genPoissonKernel 1 (3 / 2) x (y : E₃) ∂μ₃ =
      0 := by
  have h := one_sub_norm_sq_mul_inner_gradient_genPoissonIntegral_three
    (f := fun _ ↦ (1 : ℝ)) (integrable_const 1) hx w
  have hfev : genPoissonIntegral 1 (3 / 2) (fun _ ↦ (1 : ℝ)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun z hz ↦
      genPoissonIntegral_one_three_halves_const hz 1
  have hgrad0 : gradient (genPoissonIntegral 1 (3 / 2) (fun _ ↦ (1 : ℝ))) x = 0 := by
    simp [gradient, hfev.fderiv_eq]
  rw [hgrad0, inner_zero_left, mul_zero] at h
  simpa only [mul_one] using h.symm

end OffCenterPoissonThree

/-! ### Section 4: Radial Derivative Bounds, Hyperbolic Distortion, and Question 1 -/

section RadialAndDistortionThree

private lemma setIntegral_openSphericalCap_inner_three {e : E₃} (he : ‖e‖ = 1) {c : ℝ}
    (hc : c ∈ Icc (-1 : ℝ) 1) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ y in openSphericalCap e c, g ⟪(y : E₃), e⟫ ∂μ₃ = (1 / 2) * ∫ t in c..1, g t := by
  have hcap : openSphericalCap e c = (fun y : S² ↦ ⟪e, (y : E₃)⟫) ⁻¹' Ioi c := by
    ext y; simp [mem_openSphericalCap, real_inner_comm]
  have hlaw := TauCeti.Probability.map_inner_uniformSphereMeasure (E := E₃) (by simp) e
  rw [finrank_euclideanSpace_fin] at hlaw
  push_cast at hlaw
  rw [show ((3 : ℝ) - 1) / 2 = 1 by norm_num,
    TauCeti.Probability.betaMeasure_one_one, he] at hlaw
  simp_rw [one_mul] at hlaw
  rw [← integral_indicator (isOpen_openSphericalCap e c).measurableSet]
  have hind : ∀ y : S², (openSphericalCap e c).indicator (fun y : S² ↦ g ⟪(y : E₃), e⟫) y =
      (Ioi c).indicator g ⟪e, (y : E₃)⟫ := fun y ↦ by
    rw [hcap]; by_cases h : ⟪e, (y : E₃)⟫ ∈ Ioi c <;> simp [h, real_inner_comm]
  simp_rw [hind]
  rw [← integral_map (by fun_prop)
      ((hg.measurable.indicator measurableSet_Ioi).aestronglyMeasurable), hlaw,
    integral_map (by fun_prop) (hg.measurable.indicator measurableSet_Ioi).aestronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  simp_rw [show ∀ x : ℝ, -1 + 2 * x = 2 * x + (-1) by intro x; ring]
  rw [intervalIntegral.integral_comp_mul_add (f := (Ioi c).indicator g) two_ne_zero]
  simp only [mul_zero, zero_add, mul_one, show (2 : ℝ) + -1 = 1 by norm_num, smul_eq_mul]
  have hint_eq : ∫ t in (-1 : ℝ)..1, (Ioi c).indicator g t = ∫ t in c..1, g t := by
    rw [intervalIntegral.integral_of_le (by linarith : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le hc.2, MeasureTheory.integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hset : Ioi c ∩ Ioc (-1 : ℝ) 1 = Ioc c 1 := by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith [hc.1], h2⟩⟩
    rw [hset]
  linarith

/-- Evaluation of `genPoissonCapExtremal 1 (3 / 2) e γ (r • e)` for `0 < r < 1`, `‖e‖ = 1`, and
any `γ : ℝ`: it equals `(1 - (1 - r ^ 2) / √(1 - 2 * r * cos γ + r ^ 2)) / r`. -/
theorem genPoissonCapExtremal_smul_three {e : E₃} (he : ‖e‖ = 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (γ : ℝ) :
    genPoissonCapExtremal 1 (3 / 2) e γ (r • e) =
      (1 - (1 - r ^ 2) / Real.sqrt (1 - 2 * r * Real.cos γ + r ^ 2)) / r := by
  set c := Real.cos γ
  have hc : c ∈ Icc (-1 : ℝ) 1 := Real.cos_mem_Icc γ
  have hre_ball : r • e ∈ ball (0 : E₃) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, he, mul_one]; exact hr1
  let K : ℝ → ℝ := fun t ↦ (1 - r ^ 2) * (max ((1 - r) ^ 2 / 2) (1 - 2 * r * t + r ^ 2)) ^
    (-(3 / 2 : ℝ))
  have hq_ge : ∀ t ∈ Icc (-1 : ℝ) 1, (1 - r) ^ 2 ≤ 1 - 2 * r * t + r ^ 2 := fun t ht ↦ by
    nlinarith [ht.2]
  have hK_cont : Continuous K := by
    refine continuous_const.mul (Continuous.rpow_const ?_ fun t ↦ Or.inl ?_)
    · exact continuous_const.max ((continuous_const.sub (continuous_const.mul continuous_id)).add
        continuous_const)
    · exact ((by positivity : 0 < (1 - r) ^ 2 / 2).trans_le (le_max_left _ _)).ne'
  have hker_eq : ∀ y : S², genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) = K ⟪(y : E₃), e⟫ :=
    fun y ↦ by
      have hy : ‖(y : E₃)‖ = 1 := norm_eq_of_mem_sphere y
      have ht : ⟪(y : E₃), e⟫ ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le]; simpa [hy, he] using abs_real_inner_le_norm (y : E₃) e
      have hnorm_sq : ‖r • e - (y : E₃)‖ ^ 2 = 1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr0.le, he, mul_one, hy,
          real_inner_smul_left, real_inner_comm e]; ring
      have hmax : max ((1 - r) ^ 2 / 2) (1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2) =
          1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2 :=
        max_eq_right (by linarith [hq_ge _ ht, sq_pos_of_pos (sub_pos.mpr hr1)])
      rw [genPoissonKernel_def, Real.rpow_one, norm_smul, Real.norm_of_nonneg hr0.le, he, mul_one,
        div_eq_mul_inv, Real.rpow_mul (norm_nonneg _), Real.rpow_two, hnorm_sq,
        ← Real.rpow_neg (by linarith [hq_ge _ ht, sq_nonneg (1 - r)])]
      dsimp only [K]; rw [hmax]
  set S := openSphericalCap e c
  have hS : MeasurableSet S := (isOpen_openSphericalCap e c).measurableSet
  have hf_decomp : ∀ y : S²,
      sphericalCapExtremalData e γ y = 2 * S.indicator (fun _ ↦ (1 : ℝ)) y - 1 := fun y ↦ by
    by_cases hy : y ∈ S
    · simp [S, c, sphericalCapExtremalData_of_mem hy, hy]; norm_num
    · simp [S, c, sphericalCapExtremalData_of_notMem hy, hy]
  have hK_int : Integrable (fun y : S² ↦ genPoissonKernel 1 (3 / 2) (r • e) (y : E₃)) μ₃ := by
    simpa only [mul_one] using integrable_genPoissonKernel_mul 1 (3 / 2) hre_ball
      (integrable_const (1 : ℝ))
  have hcap_int : Integrable (fun y : S² ↦
      genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) * S.indicator (fun _ ↦ (1 : ℝ)) y) μ₃ :=
    (hK_int.indicator hS).congr (ae_of_all _ fun y ↦ by by_cases hy : y ∈ S <;> simp [hy])
  rw [genPoissonCapExtremal_def, genPoissonIntegral_def]
  have hcongr : (fun y : S² ↦
      genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) * sphericalCapExtremalData e γ y) =
      fun y : S² ↦ 2 * (genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) *
        S.indicator (fun _ ↦ (1 : ℝ)) y) -
        genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) := by ext y; rw [hf_decomp y]; ring
  rw [hcongr, integral_sub (hcap_int.const_mul 2) hK_int, integral_const_mul,
    integral_genPoissonKernel_one_three_halves hre_ball]
  have hcap_eq : ∫ y : S², genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) *
      S.indicator (fun _ ↦ (1 : ℝ)) y ∂μ₃ = ∫ y in S, K ⟪(y : E₃), e⟫ ∂μ₃ := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ S <;> simp [hy, hker_eq y]
  rw [hcap_eq, setIntegral_openSphericalCap_inner_three he hc hK_cont]
  let F0 : ℝ → ℝ := fun t ↦ (1 - r ^ 2) / (r * Real.sqrt (1 - 2 * r * t + r ^ 2))
  have hderiv : ∀ t ∈ uIcc c 1, HasDerivAt F0 (K t) t := fun t ht ↦ by
    rw [uIcc_of_le hc.2] at ht
    have ht_Icc : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hc.1, ht.1], ht.2⟩
    have hq_pos : 0 < 1 - 2 * r * t + r ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr1)) (hq_ge t ht_Icc)
    have hmax : max ((1 - r) ^ 2 / 2) (1 - 2 * r * t + r ^ 2) = 1 - 2 * r * t + r ^ 2 :=
      max_eq_right (by linarith [hq_ge t ht_Icc, sq_pos_of_pos (sub_pos.mpr hr1)])
    have hd_q : HasDerivAt (fun s : ℝ ↦ 1 - 2 * r * s + r ^ 2) (-2 * r) t :=
      ((((hasDerivAt_id' t).const_mul (2 * r)).const_sub 1).add_const (r ^ 2)).congr_deriv
        (by ring)
    have hd_F : HasDerivAt (fun s : ℝ ↦ ((1 - r ^ 2) / r) *
        (1 - 2 * r * s + r ^ 2) ^ (-(1 / 2 : ℝ))) (K t) t := by
      refine (hd_q.rpow_const (Or.inl hq_pos.ne')).const_mul ((1 - r ^ 2) / r) |>.congr_deriv ?_
      dsimp only [K]; rw [hmax, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
      field_simp [hr0.ne']
    refine hd_F.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_zero
      ((continuous_const.sub (continuous_const.mul continuous_id)).add continuous_const)).mem_nhds
      hq_pos] with s (hs : 0 < 1 - 2 * r * s + r ^ 2)
    dsimp only [F0]
    rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
    field_simp [hr0.ne', (Real.sqrt_pos.mpr hs).ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hK_cont.intervalIntegrable c 1)]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsq1 : Real.sqrt (1 - 2 * r * 1 + r ^ 2) = 1 - r := by
    rw [show 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 by ring, Real.sqrt_sq h1r.le]
  have hqc_pos : 0 < 1 - 2 * r * c + r ^ 2 := lt_of_lt_of_le (sq_pos_of_pos h1r) (hq_ge c hc)
  dsimp only [F0]
  rw [hsq1]
  field_simp [hr0.ne', h1r.ne', (Real.sqrt_pos.mpr hqc_pos).ne']
  ring

/-- Pointwise range `genPoissonIntegral 1 (3 / 2) f x ∈ [-1, 1]` on `ball 0 1` for `[-1, 1]`-valued
boundary data `f`. -/
theorem genPoissonIntegral_one_three_halves_mem_Icc {f : S² → ℝ}
    (hf : AEStronglyMeasurable f μ₃) (hbdd : ∀ y, f y ∈ Icc (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    genPoissonIntegral 1 (3 / 2) f x ∈ Icc (-1 : ℝ) 1 := by
  have hf_int : Integrable f μ₃ :=
    Integrable.of_bound hf 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr (hbdd y))
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← genPoissonIntegral_one_three_halves_const hx (-1)]
    rw [genPoissonIntegral_def, genPoissonIntegral_def]
    exact integral_mono (integrable_genPoissonKernel_mul 1 (3 / 2) hx (integrable_const (-1)))
      (integrable_genPoissonKernel_mul 1 (3 / 2) hx hf_int) fun y ↦
        mul_le_mul_of_nonneg_left (hbdd y).1 (genPoissonKernel_pos 1 (3 / 2) hx y.2).le
  · conv_rhs => rw [← genPoissonIntegral_one_three_halves_const hx 1]
    rw [genPoissonIntegral_def, genPoissonIntegral_def]
    exact integral_mono (integrable_genPoissonKernel_mul 1 (3 / 2) hx hf_int)
      (integrable_genPoissonKernel_mul 1 (3 / 2) hx (integrable_const 1)) fun y ↦
        mul_le_mul_of_nonneg_left (hbdd y).2 (genPoissonKernel_pos 1 (3 / 2) hx y.2).le

private lemma integrable_poissonGradMultiplier_mul_genPoissonKernel_mul_three
    {x : E₃} (hx : x ∈ ball 0 1) (w : E₃) {g : S² → ℝ} (hg : Integrable g μ₃) :
    Integrable (fun y : S² ↦ poissonGradMultiplier x w (y : E₃) *
      genPoissonKernel 1 (3 / 2) x (y : E₃) * g y) μ₃ := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hmult_cont : Continuous fun y : S² ↦ poissonGradMultiplier x w (y : E₃) := by
    have hne : ∀ y : S², ‖x - (y : E₃)‖ ^ 2 ≠ 0 := fun y ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦
        lt_irrefl (1 : ℝ) (by rw [h, norm_eq_of_mem_sphere y] at hx1; exact hx1)))
    dsimp only [poissonGradMultiplier]
    refine Continuous.sub continuous_const (Continuous.div ?_ ?_ hne)
    · fun_prop
    · fun_prop
  obtain ⟨MΨ, hMΨ⟩ := isCompact_univ.exists_bound_of_continuousOn hmult_cont.continuousOn
  simpa only [mul_assoc] using (integrable_genPoissonKernel_mul 1 (3 / 2) hx hg).bdd_mul
    hmult_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ hMΨ y (mem_univ y))

private lemma gradient_genPoissonIntegral_three_eq_zero_of_abs_eq_one {f : S² → ℝ}
    (hf_int : Integrable f μ₃) (hbdd : ∀ y, f y ∈ Icc (-1 : ℝ) 1) {x : E₃} (hx : x ∈ ball 0 1)
    (ha1 : |genPoissonIntegral 1 (3 / 2) f x| = 1) :
    gradient (genPoissonIntegral 1 (3 / 2) f) x = 0 := by
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
  suffices ∀ w : E₃, ⟪gradient (genPoissonIntegral 1 (3 / 2) f) x, w⟫ = 0 from
    ext_inner_right ℝ fun w ↦ by rw [this w, inner_zero_left]
  intro w
  have hgrad := one_sub_norm_sq_mul_inner_gradient_genPoissonIntegral_three hf_int hx w
  have hi1 := integrable_genPoissonKernel_mul 1 (3 / 2) hx (integrable_const (1 : ℝ))
  have hi2 := integrable_genPoissonKernel_mul 1 (3 / 2) hx hf_int
  rcases eq_or_eq_neg_of_abs_eq ha1 with hpos1 | hneg1
  · have hzero_int : ∫ y : S², genPoissonKernel 1 (3 / 2) x (y : E₃) * (1 - f y) ∂μ₃ = 0 := by
      have hsub : (fun y : S² ↦ genPoissonKernel 1 (3 / 2) x (y : E₃) * (1 - f y)) =
          fun y : S² ↦ genPoissonKernel 1 (3 / 2) x (y : E₃) * 1 -
            genPoissonKernel 1 (3 / 2) x (y : E₃) * f y := by ext y; ring
      rw [hsub, integral_sub hi1 hi2, ← genPoissonIntegral_def,
        genPoissonIntegral_one_three_halves_const hx 1, ← genPoissonIntegral_def, hpos1, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y ↦
      mul_nonneg (genPoissonKernel_pos 1 (3 / 2) hx y.2).le (sub_nonneg.mpr (hbdd y).2))
      (integrable_genPoissonKernel_mul 1 (3 / 2) hx ((integrable_const 1).sub hf_int))).mp
      hzero_int
    have hrhs : ∫ y : S², poissonGradMultiplier x w (y : E₃) *
        genPoissonKernel 1 (3 / 2) x (y : E₃) * f y ∂μ₃ = 0 := by
      calc _ = ∫ y : S², poissonGradMultiplier x w (y : E₃) *
          genPoissonKernel 1 (3 / 2) x (y : E₃) * 1 ∂μ₃ :=
            integral_congr_ae (hae.mono fun y hy ↦ by
              have hkp := (genPoissonKernel_pos 1 (3 / 2) hx y.2).ne'
              have h1 : f y = 1 := by linarith [(mul_eq_zero.mp hy).resolve_left hkp]
              rw [h1])
        _ = 0 := by
            simpa only [mul_one] using
              integral_poissonGradMultiplier_mul_genPoissonKernel_three hx w
    rw [hrhs] at hgrad
    exact (mul_eq_zero.mp hgrad).resolve_left h1x2.ne'
  · have hzero_int : ∫ y : S², genPoissonKernel 1 (3 / 2) x (y : E₃) * (f y + 1) ∂μ₃ = 0 := by
      have hadd : (fun y : S² ↦ genPoissonKernel 1 (3 / 2) x (y : E₃) * (f y + 1)) =
          fun y : S² ↦ genPoissonKernel 1 (3 / 2) x (y : E₃) * f y +
            genPoissonKernel 1 (3 / 2) x (y : E₃) * 1 := by ext y; ring
      rw [hadd, integral_add hi2 hi1, ← genPoissonIntegral_def, ← genPoissonIntegral_def,
        genPoissonIntegral_one_three_halves_const hx 1, hneg1]
      ring
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun y ↦ by
      dsimp only [Pi.add_apply]
      exact mul_nonneg (genPoissonKernel_pos 1 (3 / 2) hx y.2).le (by linarith [(hbdd y).1]))
      (integrable_genPoissonKernel_mul 1 (3 / 2) hx (hf_int.add (integrable_const 1)))).mp
      hzero_int
    have hrhs : ∫ y : S², poissonGradMultiplier x w (y : E₃) *
        genPoissonKernel 1 (3 / 2) x (y : E₃) * f y ∂μ₃ = 0 := by
      calc _ = ∫ y : S², poissonGradMultiplier x w (y : E₃) *
          genPoissonKernel 1 (3 / 2) x (y : E₃) * (-1) ∂μ₃ :=
            integral_congr_ae (hae.mono fun y hy ↦ by
              dsimp only [Pi.add_apply, Pi.zero_apply] at hy
              have hkp := (genPoissonKernel_pos 1 (3 / 2) hx y.2).ne'
              have h1 : f y = -1 := by linarith [(mul_eq_zero.mp hy).resolve_left hkp]
              rw [h1])
        _ = 0 := by
            simp only [mul_neg, mul_one, integral_neg, neg_eq_zero]
            exact integral_poissonGradMultiplier_mul_genPoissonKernel_three hx w
    rw [hrhs] at hgrad
    exact (mul_eq_zero.mp hgrad).resolve_left h1x2.ne'

private lemma poissonGradMultiplier_radial_eq {e : E₃} (he : ‖e‖ = 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (y : S²) :
    poissonGradMultiplier (r • e) e (y : E₃) =
      (-4 * r ^ 2 - 3 * (1 - r ^ 2)) / (2 * r) +
        3 * (1 - r ^ 2) ^ 2 / (2 * r * (1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2)) := by
  have hy : ‖(y : E₃)‖ = 1 := norm_eq_of_mem_sphere y
  have hnorm_sq : ‖r • e - (y : E₃)‖ ^ 2 = 1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr0.le, he, mul_one, hy,
      real_inner_smul_left, real_inner_comm e]; ring
  have hpos_q : 0 < 1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2 := by
    rw [← hnorm_sq]
    refine sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))
    have h1 : ‖r • e‖ = 1 := by rw [h, hy]
    rw [norm_smul, Real.norm_of_nonneg hr0.le, he, mul_one] at h1; exact hr1.ne h1
  have hxe_inner : ⟪r • e, e⟫ = r := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hxy_inner : ⟪r • e - (y : E₃), e⟫ = r - ⟪(y : E₃), e⟫ := by rw [inner_sub_left, hxe_inner]
  rw [poissonGradMultiplier_def, norm_smul, Real.norm_of_nonneg hr0.le, he, mul_one,
    hxe_inner, hxy_inner, hnorm_sq]
  field_simp [hr0.ne', hpos_q.ne']; ring

private lemma integral_poissonGradMultiplier_radial_cap_three {e : E₃} (he : ‖e‖ = 1) {r a : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (ha : a ∈ Ioo (-1 : ℝ) 1) :
    let s_c := (1 - r ^ 2) / (1 - r * a)
    let c := (1 + r ^ 2 - s_c ^ 2) / (2 * r)
    ∫ y : S², poissonGradMultiplier (r • e) e (y : E₃) *
      genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) *
      sphericalCapExtremalData e (Real.arccos c) y ∂μ₃ =
      (3 - r * a) * ((1 - a ^ 2) / 2) := by
  intro s_c c
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1ra_pos : 0 < 1 - r * a := by nlinarith [ha.2]
  have hs_c_pos : 0 < s_c := div_pos h1r2_pos h1ra_pos
  have hc_Icc : c ∈ Icc (-1 : ℝ) 1 := by
    have hs_c_gt : 1 - r < s_c := by
      dsimp [s_c]; rw [lt_div_iff₀ h1ra_pos]
      have : 0 < (1 - r) * (r * (1 + a)) :=
        mul_pos (sub_pos.mpr hr1) (mul_pos hr0 (by linarith [ha.1]))
      linarith
    have hs_c_lt : s_c < 1 + r := by
      dsimp [s_c]; rw [div_lt_iff₀ h1ra_pos]
      have : 0 < (1 + r) * (r * (1 - a)) :=
        mul_pos (by positivity) (mul_pos hr0 (by linarith [ha.2]))
      linarith
    refine ⟨?_, ?_⟩ <;> dsimp only [c]
    · rw [le_div_iff₀ (by positivity)]; nlinarith [hs_c_lt, hs_c_pos]
    · rw [div_le_iff₀ (by positivity)]; nlinarith [hs_c_gt, sub_pos.mpr hr1]
  have hcosγ : Real.cos (Real.arccos c) = c := Real.cos_arccos hc_Icc.1 hc_Icc.2
  have hqc_eq : 1 - 2 * r * c + r ^ 2 = s_c ^ 2 := by dsimp [c]; field_simp [hr0.ne']; ring
  have hre_ball : r • e ∈ ball (0 : E₃) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le, he, mul_one]; exact hr1
  set S := openSphericalCap e c
  have hS : MeasurableSet S := (isOpen_openSphericalCap e c).measurableSet
  have hgc_ind : ∀ y : S², sphericalCapExtremalData e (Real.arccos c) y =
      2 * S.indicator (fun _ ↦ (1 : ℝ)) y - 1 := fun y ↦ by
    by_cases hy : y ∈ S
    · have hy' : y ∈ openSphericalCap e (Real.cos (Real.arccos c)) := by rwa [hcosγ]
      simp [sphericalCapExtremalData_of_mem hy', hy]; norm_num
    · have hy' : y ∉ openSphericalCap e (Real.cos (Real.arccos c)) := by rwa [hcosγ]
      simp [sphericalCapExtremalData_of_notMem hy', hy]
  have h1 := integrable_poissonGradMultiplier_mul_genPoissonKernel_mul_three hre_ball e
    (integrable_const (1 : ℝ))
  have h1_ind : Integrable (fun y : S² ↦ poissonGradMultiplier (r • e) e (y : E₃) *
      genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) * S.indicator (fun _ ↦ (1 : ℝ)) y) μ₃ :=
    (h1.indicator hS).congr (ae_of_all _ fun y ↦ by by_cases hy : y ∈ S <;> simp [hy])
  have hsplit : (fun y : S² ↦ poissonGradMultiplier (r • e) e (y : E₃) *
      genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) *
      sphericalCapExtremalData e (Real.arccos c) y) =
      fun y : S² ↦ 2 * (poissonGradMultiplier (r • e) e (y : E₃) *
        genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) * S.indicator (fun _ ↦ (1 : ℝ)) y) -
        poissonGradMultiplier (r • e) e (y : E₃) *
          genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) * 1 := by ext y; rw [hgc_ind y]; ring
  rw [hsplit, integral_sub (h1_ind.const_mul 2) h1, integral_const_mul]
  have hzero := integral_poissonGradMultiplier_mul_genPoissonKernel_three hre_ball e
  simp only [mul_one] at h1 hzero ⊢
  rw [hzero, sub_zero]
  let qclamp : ℝ → ℝ := fun t ↦ max ((1 - r) ^ 2 / 2) (1 - 2 * r * t + r ^ 2)
  let H : ℝ → ℝ := fun t ↦
    ((-4 * r ^ 2 - 3 * (1 - r ^ 2)) / (2 * r) + 3 * (1 - r ^ 2) ^ 2 / (2 * r * qclamp t)) *
      ((1 - r ^ 2) * (qclamp t) ^ (-(3 / 2 : ℝ)))
  have hq_ge : ∀ t ∈ Icc (-1 : ℝ) 1, (1 - r) ^ 2 ≤ 1 - 2 * r * t + r ^ 2 := fun t ht ↦ by
    nlinarith [ht.2]
  have hqclamp_pos : ∀ t, 0 < qclamp t := fun t ↦
    lt_of_lt_of_le (by positivity : 0 < (1 - r) ^ 2 / 2) (le_max_left _ _)
  have hH_cont : Continuous H := by
    have hqc_cont : Continuous qclamp :=
      continuous_const.max ((continuous_const.sub (continuous_const.mul continuous_id)).add
        continuous_const)
    exact (continuous_const.add (continuous_const.div (continuous_const.mul hqc_cont)
      fun t ↦ mul_ne_zero (by positivity) (hqclamp_pos t).ne')).mul
      (continuous_const.mul (hqc_cont.rpow_const fun t ↦ Or.inl (hqclamp_pos t).ne'))
  have hcap_H : ∫ y : S², poissonGradMultiplier (r • e) e (y : E₃) *
      genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) * S.indicator (fun _ ↦ (1 : ℝ)) y ∂μ₃ =
      ∫ y in S, H ⟪(y : E₃), e⟫ ∂μ₃ := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ S
    · simp only [hy, indicator_of_mem, mul_one]
      have hy_n : ‖(y : E₃)‖ = 1 := norm_eq_of_mem_sphere y
      have ht : ⟪(y : E₃), e⟫ ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le]; simpa [hy_n, he] using abs_real_inner_le_norm (y : E₃) e
      have hnorm_sq : ‖r • e - (y : E₃)‖ ^ 2 = 1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr0.le, he, mul_one, hy_n,
          real_inner_smul_left, real_inner_comm e]; ring
      have hmax : qclamp ⟪(y : E₃), e⟫ = 1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2 :=
        max_eq_right (by linarith [hq_ge _ ht, sq_pos_of_pos (sub_pos.mpr hr1)])
      have hker_eq : genPoissonKernel 1 (3 / 2) (r • e) (y : E₃) =
          (1 - r ^ 2) * (1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2) ^ (-(3 / 2 : ℝ)) := by
        rw [genPoissonKernel_def, Real.rpow_one, norm_smul, Real.norm_of_nonneg hr0.le, he,
          mul_one, div_eq_mul_inv, Real.rpow_mul (norm_nonneg _), Real.rpow_two, hnorm_sq,
          ← Real.rpow_neg (by linarith [hq_ge _ ht, sq_nonneg (1 - r)])]
      rw [poissonGradMultiplier_radial_eq he hr0 hr1 y, hker_eq]
      dsimp only [H]; rw [hmax]
    · simp [hy]
  rw [hcap_H, setIntegral_openSphericalCap_inner_three he hc_Icc hH_cont]
  let F1 : ℝ → ℝ := fun t ↦ ((1 - r ^ 2) / (2 * r ^ 2)) *
    (2 - (3 + r ^ 2) * (1 - 2 * r * t + r ^ 2) ^ (-(1 / 2 : ℝ)) +
      (1 - r ^ 2) ^ 2 * (1 - 2 * r * t + r ^ 2) ^ (-(3 / 2 : ℝ)))
  have hderiv : ∀ t ∈ uIcc c 1, HasDerivAt F1 (H t) t := fun t ht ↦ by
    rw [uIcc_of_le hc_Icc.2] at ht
    have ht_Icc : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hc_Icc.1, ht.1], ht.2⟩
    have hq_pos : 0 < 1 - 2 * r * t + r ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr1)) (hq_ge t ht_Icc)
    have hmax : qclamp t = 1 - 2 * r * t + r ^ 2 :=
      max_eq_right (by linarith [hq_ge t ht_Icc, sq_pos_of_pos (sub_pos.mpr hr1)])
    have hd_q : HasDerivAt (fun s : ℝ ↦ 1 - 2 * r * s + r ^ 2) (-2 * r) t :=
      ((((hasDerivAt_id' t).const_mul (2 * r)).const_sub 1).add_const (r ^ 2)).congr_deriv
        (by ring)
    have hd1 : HasDerivAt (fun s : ℝ ↦ (3 + r ^ 2) * (1 - 2 * r * s + r ^ 2) ^ (-(1 / 2 : ℝ)))
        ((3 + r ^ 2) * (-2 * r * -(1 / 2 : ℝ) * (1 - 2 * r * t + r ^ 2) ^ (-(1 / 2 : ℝ) - 1))) t :=
      (hd_q.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hq_pos.ne')).const_mul (3 + r ^ 2)
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ (1 - r ^ 2) ^ 2 * (1 - 2 * r * s + r ^ 2) ^ (-(3 / 2 : ℝ)))
        ((1 - r ^ 2) ^ 2 * (-2 * r * -(3 / 2 : ℝ) *
          (1 - 2 * r * t + r ^ 2) ^ (-(3 / 2 : ℝ) - 1))) t :=
      (hd_q.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hq_pos.ne')).const_mul ((1 - r ^ 2) ^ 2)
    have hd_inner := ((hasDerivAt_const t (2 : ℝ)).sub hd1).add hd2
    refine (hd_inner.const_mul ((1 - r ^ 2) / (2 * r ^ 2))).congr_deriv ?_
    dsimp only [H]
    rw [hmax, Real.rpow_sub_one hq_pos.ne' (-(3 / 2 : ℝ)),
      show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
    field_simp [hr0.ne', hq_pos.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hH_cont.intervalIntegrable c 1)]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hF1_one : F1 1 = 0 := by
    dsimp only [F1]
    rw [show 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 by ring,
      ← Real.rpow_natCast (1 - r) 2, ← Real.rpow_mul h1r.le, ← Real.rpow_mul h1r.le]
    push_cast
    rw [show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
      show (2 : ℝ) * -(3 / 2 : ℝ) = -(3 : ℕ) by norm_num,
      Real.rpow_neg_one, Real.rpow_neg h1r.le, Real.rpow_natCast]
    field_simp [hr0.ne', h1r.ne']; ring
  have hF1_c : F1 c = -((3 - r * a) * ((1 - a ^ 2) / 2)) := by
    dsimp only [F1]
    rw [hqc_eq, ← Real.rpow_natCast s_c 2, ← Real.rpow_mul hs_c_pos.le,
      ← Real.rpow_mul hs_c_pos.le]
    push_cast
    rw [show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
      show (2 : ℝ) * -(3 / 2 : ℝ) = -(3 : ℕ) by norm_num,
      Real.rpow_neg_one, Real.rpow_neg hs_c_pos.le, Real.rpow_natCast]
    dsimp only [s_c]
    field_simp [hr0.ne', h1r2_pos.ne', h1ra_pos.ne']; ring
  rw [hF1_one, hF1_c]; ring

/-- Sharp radial-derivative upper bound for `genPoissonIntegral 1 (3 / 2) f` on `𝔹³` when `f` is
a.e.-measurable on `S²` with values in `[-1, 1]`. -/
theorem radialDeriv_genPoissonIntegral_three_le {f : S² → ℝ}
    (hf : AEStronglyMeasurable f μ₃) (hbdd : ∀ y, f y ∈ Icc (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    radialDeriv (genPoissonIntegral 1 (3 / 2) f) x ≤
      ((3 - ‖x‖ * genPoissonIntegral 1 (3 / 2) f x) / (1 - ‖x‖ ^ 2)) *
        ((1 - (genPoissonIntegral 1 (3 / 2) f x) ^ 2) / 2) := by
  have hr1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1r2_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set a := genPoissonIntegral 1 (3 / 2) f x
  have hf_int : Integrable f μ₃ :=
    Integrable.of_bound hf 1 (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_le.mpr (hbdd y))
  have ha_abs : |a| ≤ 1 := abs_le.mpr (genPoissonIntegral_one_three_halves_mem_Icc hf hbdd hx)
  by_cases hx0 : x = 0
  · subst hx0
    rw [radialDeriv_zero]
    exact mul_nonneg (by norm_num) (div_nonneg (by nlinarith [abs_le.mp ha_abs]) zero_le_two)
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  by_cases ha1 : |a| = 1
  · rw [radialDeriv_def, gradient_genPoissonIntegral_three_eq_zero_of_abs_eq_one hf_int hbdd hx ha1,
      inner_zero_left, show 1 - a ^ 2 = 0 by nlinarith [sq_abs a, ha1]]
    norm_num
  have ha_Ioo : a ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (lt_of_le_of_ne ha_abs ha1)
  set r := ‖x‖
  set e := r⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
  have hxe : x = r • e := by simp [e, smul_smul, hr0.ne']
  have h1ra_pos : 0 < 1 - r * a := by nlinarith [ha_Ioo.2]
  set s_c : ℝ := (1 - r ^ 2) / (1 - r * a)
  have hs_c_pos : 0 < s_c := div_pos h1r2_pos h1ra_pos
  set c : ℝ := (1 + r ^ 2 - s_c ^ 2) / (2 * r)
  have hc_Icc : c ∈ Icc (-1 : ℝ) 1 := by
    have hs_c_gt : 1 - r < s_c := by
      dsimp [s_c]; rw [lt_div_iff₀ h1ra_pos]
      have : 0 < (1 - r) * (r * (1 + a)) :=
        mul_pos (sub_pos.mpr hr1) (mul_pos hr0 (by linarith [ha_Ioo.1]))
      linarith
    have hs_c_lt : s_c < 1 + r := by
      dsimp [s_c]; rw [div_lt_iff₀ h1ra_pos]
      have : 0 < (1 + r) * (r * (1 - a)) :=
        mul_pos (by positivity) (mul_pos hr0 (by linarith [ha_Ioo.2]))
      linarith
    refine ⟨?_, ?_⟩ <;> dsimp only [c]
    · rw [le_div_iff₀ (by positivity)]; nlinarith [hs_c_lt, hs_c_pos]
    · rw [div_le_iff₀ (by positivity)]; nlinarith [hs_c_gt, sub_pos.mpr hr1]
  set γ := Real.arccos c
  have hcosγ : Real.cos γ = c := Real.cos_arccos hc_Icc.1 hc_Icc.2
  have hqc_eq : 1 - 2 * r * c + r ^ 2 = s_c ^ 2 := by dsimp [c]; field_simp [hr0.ne']; ring
  set gc := sphericalCapExtremalData e γ
  have hgc_int : Integrable gc μ₃ := integrable_sphericalCapExtremalData e γ
  have hgc_val_x : genPoissonIntegral 1 (3 / 2) gc x = a := by
    rw [hxe, ← genPoissonCapExtremal_def, genPoissonCapExtremal_smul_three he hr0 hr1 γ,
      hcosγ, hqc_eq, Real.sqrt_sq hs_c_pos.le]
    dsimp only [s_c]; field_simp [hr0.ne', h1r2_pos.ne', h1ra_pos.ne']; ring
  set Ψ_c : ℝ := (-4 * r ^ 2 - 3 * (1 - r ^ 2)) / (2 * r) +
    3 * (1 - r ^ 2) ^ 2 / (2 * r * s_c ^ 2)
  have hnp : ∀ y : S², 0 ≤ (poissonGradMultiplier x e (y : E₃) - Ψ_c) *
      genPoissonKernel 1 (3 / 2) x (y : E₃) * (gc y - f y) := fun y ↦ by
    have hker_pos := (genPoissonKernel_pos 1 (3 / 2) hx y.2).le
    have hy : ‖(y : E₃)‖ = 1 := norm_eq_of_mem_sphere y
    have hq_pos : 0 < 1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2 := by
      have ht : ⟪(y : E₃), e⟫ ≤ 1 := by simpa [hy, he] using real_inner_le_norm (y : E₃) e
      nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]
    rw [hxe, poissonGradMultiplier_radial_eq he hr0 hr1 y, ← hxe]
    by_cases hmem : y ∈ openSphericalCap e (Real.cos γ)
    · have hgt : c < ⟪(y : E₃), e⟫ := by simpa only [hcosγ] using mem_openSphericalCap.mp hmem
      have hdiv_ge : 3 * (1 - r ^ 2) ^ 2 / (2 * r * s_c ^ 2) ≤
          3 * (1 - r ^ 2) ^ 2 / (2 * r * (1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by rw [← hqc_eq]; nlinarith) (by positivity))
      dsimp only [gc]
      rw [sphericalCapExtremalData_of_mem hmem]
      exact mul_nonneg (mul_nonneg (by dsimp [Ψ_c]; linarith) hker_pos)
        (sub_nonneg.mpr (hbdd y).2)
    · have hle : ⟪(y : E₃), e⟫ ≤ c := by
        rw [← hcosγ]; exact not_lt.mp (mt mem_openSphericalCap.mpr hmem)
      have hdiv_le : 3 * (1 - r ^ 2) ^ 2 / (2 * r * (1 - 2 * r * ⟪(y : E₃), e⟫ + r ^ 2)) ≤
          3 * (1 - r ^ 2) ^ 2 / (2 * r * s_c ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by rw [← hqc_eq]; nlinarith) (by positivity))
      dsimp only [gc]
      rw [sphericalCapExtremalData_of_notMem hmem]
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by dsimp [Ψ_c]; linarith) hker_pos)
        (by linarith [(hbdd y).1])
  have hint_nn : 0 ≤ ∫ y : S², (poissonGradMultiplier x e (y : E₃) - Ψ_c) *
      genPoissonKernel 1 (3 / 2) x (y : E₃) * (gc y - f y) ∂μ₃ := integral_nonneg hnp
  have hi_gc := integrable_poissonGradMultiplier_mul_genPoissonKernel_mul_three hx e hgc_int
  have hi_f := integrable_poissonGradMultiplier_mul_genPoissonKernel_mul_three hx e hf_int
  have hi_c1 := integrable_genPoissonKernel_mul 1 (3 / 2) hx hgc_int
  have hi_c2 := integrable_genPoissonKernel_mul 1 (3 / 2) hx hf_int
  have hi_csub := integrable_genPoissonKernel_mul 1 (3 / 2) hx (hgc_int.sub hf_int)
  have hmean_eq : ∫ y : S², Ψ_c * (genPoissonKernel 1 (3 / 2) x (y : E₃) *
      (gc y - f y)) ∂μ₃ = 0 := by
    rw [integral_const_mul]
    have hsub_fn : (fun y : S² ↦ genPoissonKernel 1 (3 / 2) x (y : E₃) * (gc y - f y)) =
        fun y : S² ↦ genPoissonKernel 1 (3 / 2) x (y : E₃) * gc y -
          genPoissonKernel 1 (3 / 2) x (y : E₃) * f y := by ext y; ring
    rw [hsub_fn, integral_sub hi_c1 hi_c2, ← genPoissonIntegral_def, ← genPoissonIntegral_def,
      hgc_val_x, sub_self, mul_zero]
  let D1 : S² → ℝ := fun y ↦
    poissonGradMultiplier x e (y : E₃) * genPoissonKernel 1 (3 / 2) x (y : E₃) * gc y -
      poissonGradMultiplier x e (y : E₃) * genPoissonKernel 1 (3 / 2) x (y : E₃) * f y
  let D2 : S² → ℝ := fun y ↦ Ψ_c * (genPoissonKernel 1 (3 / 2) x (y : E₃) * (gc y - f y))
  have hD1 : Integrable D1 μ₃ := hi_gc.sub hi_f
  have hD2 : Integrable D2 μ₃ := hi_csub.const_mul Ψ_c
  have hfun_eq : (fun y : S² ↦ (poissonGradMultiplier x e (y : E₃) - Ψ_c) *
      genPoissonKernel 1 (3 / 2) x (y : E₃) * (gc y - f y)) = fun y ↦ D1 y - D2 y := by
    ext y; dsimp only [D1, D2]; ring
  rw [hfun_eq, integral_sub hD1 hD2] at hint_nn
  have hD1_eq : ∫ y : S², D1 y ∂μ₃ =
      (∫ y : S², poissonGradMultiplier x e (y : E₃) *
        genPoissonKernel 1 (3 / 2) x (y : E₃) * gc y ∂μ₃) -
      ∫ y : S², poissonGradMultiplier x e (y : E₃) *
        genPoissonKernel 1 (3 / 2) x (y : E₃) * f y ∂μ₃ := integral_sub hi_gc hi_f
  have hD2_eq : ∫ y : S², D2 y ∂μ₃ = 0 := hmean_eq
  rw [hD1_eq, hD2_eq, sub_zero] at hint_nn
  have hgrad_f := one_sub_norm_sq_mul_inner_gradient_genPoissonIntegral_three hf_int hx e
  have hcap_eval := integral_poissonGradMultiplier_radial_cap_three he hr0 hr1 ha_Ioo
  dsimp only at hcap_eval
  rw [← hxe] at hcap_eval
  have hrad_le : (1 - r ^ 2) * radialDeriv (genPoissonIntegral 1 (3 / 2) f) x ≤
      (3 - r * a) * ((1 - a ^ 2) / 2) := by
    rw [radialDeriv_def, show ‖x‖⁻¹ • x = e from rfl, hgrad_f]
    linarith [hint_nn, hcap_eval]
  rw [div_mul_eq_mul_div, mul_div_assoc', le_div_iff₀ h1r2_pos, mul_comm _ (1 - r ^ 2)]
  exact hrad_le.trans_eq (by ring)

/-- Sharp two-sided radial derivative bounds for harmonic maps `u : 𝔹³ → (-1, 1)` on `ball 0 1`. -/
theorem radialDeriv_bounds_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    ((-3 - ‖x‖ * u x) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2) ≤ radialDeriv u x ∧
      radialDeriv u x ≤ ((3 - ‖x‖ * u x) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2) := by
  have hupper_gen : ∀ {w : E₃ → ℝ}, HarmonicOnNhd w (ball 0 1) →
      (∀ y ∈ ball (0 : E₃) 1, w y ∈ Ioo (-1 : ℝ) 1) →
      radialDeriv w x ≤ ((3 - ‖x‖ * w x) / (1 - ‖x‖ ^ 2)) * ((1 - w x ^ 2) / 2) := by
    intro w hw hw_bdd
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    by_cases hx0 : x = 0
    · subst hx0; rw [radialDeriv_zero]
      have hw0 := hw_bdd 0 (mem_ball_self one_pos)
      exact mul_nonneg (by norm_num) (div_nonneg (by nlinarith [hw0.1, hw0.2]) zero_le_two)
    have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hev : ∀ᶠ ρ : ℝ in 𝓝[<] 1,
        ρ * radialDeriv w x ≤
          ((3 - (‖x‖ / ρ) * w x) / (1 - (‖x‖ / ρ) ^ 2)) * ((1 - w x ^ 2) / 2) := by
      filter_upwards [Ioo_mem_nhdsLT hx1] with ρ ⟨hρx, hρ1⟩
      have hρ0 : 0 < ρ := hr0.trans hρx
      obtain ⟨g, hg_cont, hg_bdd, -, hgx, hgrad⟩ :=
        exists_genPoissonIntegral_approx_three hw hw_bdd hx hρ0 hρx hρ1
      have hz_ball : ρ⁻¹ • x ∈ ball 0 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le]
        exact (inv_mul_lt_iff₀ hρ0).mpr (by linarith)
      have hdir : ‖ρ⁻¹ • x‖⁻¹ • (ρ⁻¹ • x) = ‖x‖⁻¹ • x := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, mul_inv_rev, inv_inv,
          smul_smul, mul_assoc, mul_inv_cancel₀ hρ0.ne', mul_one]
      have hrad : radialDeriv (genPoissonIntegral 1 (3 / 2) g) (ρ⁻¹ • x) = ρ * radialDeriv w x := by
        rw [radialDeriv_def, hgrad, hdir, real_inner_smul_left, radialDeriv_def]
      have hzn : ‖ρ⁻¹ • x‖ = ‖x‖ / ρ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, inv_mul_eq_div]
      have hle := radialDeriv_genPoissonIntegral_three_le hg_cont.aestronglyMeasurable hg_bdd
        hz_ball
      rwa [hrad, hgx, hzn] at hle
    have hrhs_cont : ContinuousAt (fun ρ : ℝ ↦
        ((3 - (‖x‖ / ρ) * w x) / (1 - (‖x‖ / ρ) ^ 2)) * ((1 - w x ^ 2) / 2)) 1 := by
      refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ ?_) continuousAt_const
      · fun_prop (disch := norm_num)
      · fun_prop (disch := norm_num)
      · rw [div_one]; nlinarith [norm_nonneg x]
    have hlhs_cont : ContinuousAt (fun ρ : ℝ ↦ ρ * radialDeriv w x) 1 := by fun_prop
    have hlim := le_of_tendsto_of_tendsto
      (hlhs_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds) hev
    simpa only [one_mul, div_one] using hlim
  refine ⟨?_, hupper_gen hu hbdd⟩
  have hle_neg := hupper_gen hu.neg fun y hy ↦ by
    dsimp only [Pi.neg_apply]
    exact ⟨by linarith [(hbdd y hy).2], by linarith [(hbdd y hy).1]⟩
  rw [radialDeriv_neg ((hu x hx).1.differentiableAt (by decide)), Pi.neg_apply, neg_sq] at hle_neg
  have hrew : -(((3 - ‖x‖ * -u x) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2)) =
      ((-3 - ‖x‖ * u x) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2) := by ring
  linarith

/-- Upper radial derivative bound for harmonic maps `u : 𝔹³ → (-1, 1)` on `ball 0 1`. -/
theorem radialDeriv_le_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    radialDeriv u x ≤ ((3 - ‖x‖ * u x) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2) :=
  (radialDeriv_bounds_of_harmonicOnNhd_three hu hbdd hx).2

/-- Lower radial derivative bound for harmonic maps `u : 𝔹³ → (-1, 1)` on `ball 0 1`. -/
theorem le_radialDeriv_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    ((-3 - ‖x‖ * u x) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2) ≤ radialDeriv u x :=
  (radialDeriv_bounds_of_harmonicOnNhd_three hu hbdd hx).1

/-- Modulus radial derivative bound for harmonic maps `u : 𝔹³ → (-1, 1)`:
`|radialDeriv u x| ≤ ((3 + ‖x‖ * |u x|) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2)`. -/
theorem abs_radialDeriv_le_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    |radialDeriv u x| ≤ ((3 + ‖x‖ * |u x|) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2) := by
  obtain ⟨hlow, hhigh⟩ := radialDeriv_bounds_of_harmonicOnNhd_three hu hbdd hx
  have h1r2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]
  have h1u2 : 0 ≤ (1 - u x ^ 2) / 2 := by nlinarith [(hbdd x hx).1, (hbdd x hx).2]
  have h1 := mul_le_mul_of_nonneg_left (neg_abs_le (u x)) (norm_nonneg x)
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (u x)) (norm_nonneg x)
  refine abs_le.mpr ⟨?_, (hhigh.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) h1r2.le) h1u2))⟩
  refine ( ?_ : -(((3 + ‖x‖ * |u x|) / (1 - ‖x‖ ^ 2)) * ((1 - u x ^ 2) / 2)) ≤ _).trans hlow
  rw [neg_mul_eq_neg_mul, ← neg_div]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) h1r2.le) h1u2

/-- Uniform radial derivative bound `|radialDeriv u x| ≤ 2 * (1 - u x ^ 2) / (1 - ‖x‖ ^ 2)`
for harmonic maps `u : 𝔹³ → (-1, 1)`. -/
theorem abs_radialDeriv_le_two_mul_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    |radialDeriv u x| ≤ 2 * (1 - u x ^ 2) / (1 - ‖x‖ ^ 2) := by
  have hr1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hu1 : |u x| < 1 := abs_lt.mpr (hbdd x hx)
  have h1r2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h1u2 : 0 ≤ (1 - u x ^ 2) / 2 := by nlinarith [(hbdd x hx).1, (hbdd x hx).2]
  have hprod : ‖x‖ * |u x| ≤ 1 := by nlinarith [norm_nonneg x, abs_nonneg (u x)]
  refine (abs_radialDeriv_le_of_harmonicOnNhd_three hu hbdd hx).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith : 3 + ‖x‖ * |u x| ≤ 4) h1r2.le) h1u2)
    |>.trans_eq (by ring)

/-- Radial-integration hyperbolic distortion bound for harmonic maps `u : 𝔹³ → (-1, 1)` on
`ball 0 1`:
`|u x| ≤ tanh ((3 / 2) * log ((1 + ‖x‖) / (1 - ‖x‖)) + artanh |u 0| + (‖x‖ - artanh ‖x‖) / 2)`. -/
theorem abs_le_tanh_hyperbolicDist_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    {x : E₃} (hx : x ∈ ball 0 1) :
    |u x| ≤ Real.tanh ((3 / 2) * Real.log ((1 + ‖x‖) / (1 - ‖x‖)) + Real.artanh |u 0| +
      (‖x‖ - Real.artanh ‖x‖) / 2) := by
  have hupper : ∀ {w : E₃ → ℝ}, HarmonicOnNhd w (ball 0 1) →
      (∀ y ∈ ball (0 : E₃) 1, w y ∈ Ioo (-1 : ℝ) 1) →
      w x ≤ Real.tanh ((3 / 2) * Real.log ((1 + ‖x‖) / (1 - ‖x‖)) + Real.artanh |w 0| +
        (‖x‖ - Real.artanh ‖x‖) / 2) := by
    intro w hw hw_bdd
    have hw0_abs : |w 0| < 1 := abs_lt.mpr (hw_bdd 0 (mem_ball_self one_pos))
    by_cases hx0 : x = 0
    · subst hx0
      simp only [norm_zero, add_zero, sub_zero, div_one, Real.log_one, mul_zero, zero_add,
        Real.artanh_zero, zero_div]
      rw [Real.tanh_artanh ⟨by linarith [abs_nonneg (w 0)], hw0_abs⟩]
      exact le_abs_self (w 0)
    set r := ‖x‖
    have hr0 : 0 < r := norm_pos_iff.mpr hx0
    have hr1 : r < 1 := mem_ball_zero_iff.mp hx
    set e := r⁻¹ • x
    have he : ‖e‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_cancel₀ hr0.ne']
    have hxe : x = r • e := by simp [e, smul_smul, hr0.ne']
    have hte_ball : ∀ t ∈ Icc 0 r, t • e ∈ ball (0 : E₃) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1, he, mul_one]
      exact ht.2.trans_lt hr1
    let G : ℝ → ℝ := fun t ↦ Real.artanh (w (t • e)) -
      (3 * Real.artanh t + Real.artanh |w 0| + (t - Real.artanh t) / 2)
    have hG_cont : ContinuousOn G (Icc 0 r) := by
      have hw_cont : ContinuousOn (fun t : ℝ ↦ w (t • e)) (Icc 0 r) :=
        ContinuousOn.comp (t := ball 0 1)
          (fun z hz ↦ (hw z hz).1.continuousAt.continuousWithinAt)
          (by fun_prop) hte_ball
      have ha_cont : ContinuousOn Real.artanh (Icc 0 r) :=
        Real.continuousOn_artanh.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans_lt hr1⟩
      exact (Real.continuousOn_artanh.comp hw_cont fun t ht ↦ hw_bdd _ (hte_ball t ht)).sub
        (((continuousOn_const.mul ha_cont).add continuousOn_const).add
          ((continuousOn_id.sub ha_cont).div_const 2))
    have hG_deriv : ∀ t ∈ Ioo 0 r,
        HasDerivAt G (radialDeriv w (t • e) / (1 - w (t • e) ^ 2) -
          (6 - t ^ 2) / (2 * (1 - t ^ 2))) t := by
      intro t ⟨ht0, htr⟩
      have ht1 : t < 1 := htr.trans hr1
      have htb := hte_ball t ⟨ht0.le, htr.le⟩
      have hd_w := hasDerivAt_comp_smul_eq_radialDeriv he ht0
        ((hw (t • e) htb).1.differentiableAt (by decide))
      have hd_lhs : HasDerivAt (fun s : ℝ ↦ Real.artanh (w (s • e)))
          (radialDeriv w (t • e) / (1 - w (t • e) ^ 2)) t :=
        (hd_w.artanh (hw_bdd _ htb)).congr_deriv (by ring)
      have hd_art := Real.hasDerivAt_artanh (mem_Ioo.mpr ⟨by linarith, ht1⟩)
      have hd_rhs : HasDerivAt
          (fun s : ℝ ↦ 3 * Real.artanh s + Real.artanh |w 0| + (s - Real.artanh s) / 2)
          ((6 - t ^ 2) / (2 * (1 - t ^ 2))) t := by
        refine (((hd_art.const_mul 3).add (hasDerivAt_const t (Real.artanh |w 0|))).add
          (((hasDerivAt_id' t).sub hd_art).div_const 2)).congr_deriv ?_
        field_simp [show 1 - t ^ 2 ≠ 0 by nlinarith]; ring
      exact hd_lhs.sub hd_rhs
    have hanti : AntitoneOn G (Icc 0 r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) hG_cont ?_ ?_
      · rw [interior_Icc]
        exact fun t ht ↦ (hG_deriv t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro t ⟨ht0, htr⟩
        rw [(hG_deriv t ⟨ht0, htr⟩).deriv]
        have ht1 : t < 1 := htr.trans hr1
        have htb := hte_ball t ⟨ht0.le, htr.le⟩
        have hwt := hw_bdd _ htb
        have h1w2 : 0 < 1 - w (t • e) ^ 2 := by nlinarith [hwt.1, hwt.2]
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
        have hrad := radialDeriv_le_of_harmonicOnNhd_three hw hw_bdd htb
        rw [norm_smul, Real.norm_of_nonneg ht0.le, he, mul_one] at hrad
        have hdiv : radialDeriv w (t • e) / (1 - w (t • e) ^ 2) ≤
            (3 - t * w (t • e)) / (2 * (1 - t ^ 2)) := by
          have := div_le_div_of_nonneg_right hrad h1w2.le
          refine this.trans_eq ?_
          field_simp [h1w2.ne', h1t2.ne']
        have hstep : (3 - t * w (t • e)) / (2 * (1 - t ^ 2)) ≤
            (6 - t ^ 2) / (2 * (1 - t ^ 2)) :=
          div_le_div_of_nonneg_right (by nlinarith [hwt.1]) (by positivity)
        linarith
    have hG0 : G 0 ≤ 0 := by
      dsimp only [G]
      simp only [zero_smul, Real.artanh_zero, mul_zero, zero_add, sub_zero, zero_div, add_zero]
      linarith [Real.artanh_le_artanh (hw_bdd 0 (mem_ball_self one_pos)).1 hw0_abs
        (le_abs_self (w 0))]
    have hGr : G r ≤ 0 := (hanti ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0.le).trans hG0
    have h3log : 3 * Real.artanh r = (3 / 2) * Real.log ((1 + r) / (1 - r)) := by
      rw [Real.artanh_eq_half_log ⟨by linarith, hr1.le⟩]; ring
    have har_le : Real.artanh (w x) ≤
        (3 / 2) * Real.log ((1 + r) / (1 - r)) + Real.artanh |w 0| + (r - Real.artanh r) / 2 := by
      dsimp only [G] at hGr
      rw [← hxe, h3log] at hGr
      linarith
    rw [← Real.tanh_artanh (hw_bdd x hx)]
    exact Real.tanh_strictMono.monotone har_le
  refine abs_le.mpr ⟨?_, hupper hu hbdd⟩
  have hneg := hupper hu.neg fun y hy ↦ by
    dsimp only [Pi.neg_apply]
    exact ⟨by linarith [(hbdd y hy).2], by linarith [(hbdd y hy).1]⟩
  simp only [Pi.neg_apply, abs_neg] at hneg
  linarith

/-- Origin-centered specialization (`u 0 = 0`) of
`abs_le_tanh_hyperbolicDist_of_harmonicOnNhd_three`. -/
theorem abs_le_tanh_hyperbolicDist_of_zero_of_harmonicOnNhd_three {u : E₃ → ℝ}
    (hu : HarmonicOnNhd u (ball 0 1)) (hbdd : ∀ y ∈ ball (0 : E₃) 1, u y ∈ Ioo (-1 : ℝ) 1)
    (hu0 : u 0 = 0) {x : E₃} (hx : x ∈ ball 0 1) :
    |u x| ≤ Real.tanh ((3 / 2) * Real.log ((1 + ‖x‖) / (1 - ‖x‖)) +
      (‖x‖ - Real.artanh ‖x‖) / 2) := by
  simpa [hu0] using abs_le_tanh_hyperbolicDist_of_harmonicOnNhd_three hu hbdd hx

end RadialAndDistortionThree

end Papers.arxiv_2111_02618
