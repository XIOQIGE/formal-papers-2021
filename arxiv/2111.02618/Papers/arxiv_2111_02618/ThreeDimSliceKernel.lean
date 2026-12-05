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

public import PaperLib.Analysis.HyperbolicHarmonic.MobiusExt
public import PaperLib.MeasureTheory.Integral.SphereSlice
public import Papers.arxiv_2111_02618.ThreeDimHarmonic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import PaperLib.Analysis.HyperbolicHarmonic.BoundaryJacobian
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball

/-!
# Three-Dimensional Poisson Gradient Multiplier and Slice-Averaged Kernel Estimates

Möbius change-of-variables identities and one-dimensional latitude-slice kernel analysis on
$\mathbb{B}^3$ supporting the three-dimensional harmonic full-gradient Schwarz–Pick inequality:

1. **Off-center Poisson gradient multiplier and Möbius pushforward**:
   * `abs_poissonGradMultiplier_le_four`: uniform pointwise bound $|Z(x, w, y)| \le 4$ on the
     off-center Poisson directional-derivative multiplier in any real inner product space.
   * `integral_mul_genPoissonKernel_three_eq_mobius` and
     `integral_poissonGradMultiplier_mul_genPoissonKernel_three_eq_mobius`: involutive Möbius
     sphere change of variables reducing $\mathbb{B}^3$ Poisson and gradient integrals to
     integrals against $\|x - \eta\|^{-1}$ on $\mathbb{S}^2$.
   * `exists_linearIsometryEquiv_map_eq_single_two`: orthogonal alignment mapping a unit vector in
     $\mathbb{R}^3$ to the third standard basis vector.
2. **Slice-averaged inverse-distance kernel $\Phi_x$**:
   * `phiThree` and `phiThree_def`: azimuthal average of $\|x - \eta\|^{-1}$ over horizontal
     circles $\eta_2 = t$ on $\mathbb{S}^2$, with continuity (`continuousOn_phiThree`), strict
     positivity (`phiThree_pos`), and sphere-to-interval disintegration formulas
     (`integral_sphere_coordTwo_mul_inv_norm_eq`, `integral_sphere_coordTwo_cap_mul_inv_norm_eq`).
   * `integral_phiThree_mass_and_moment` and `monotoneOn_phiThree_left`: mass/first-moment
     identities and monotonicity on $[-1, x_2]$ (pointwise and integral slice bounds follow in
     `ThreeDimSliceBounds.lean`).

## Main declarations

* `abs_poissonGradMultiplier_le_four`.
* `integral_mul_genPoissonKernel_three_eq_mobius`,
  `integral_poissonGradMultiplier_mul_genPoissonKernel_three_eq_mobius`,
  `exists_linearIsometryEquiv_map_eq_single_two`.
* `phiThree`, `phiThree_def`, `continuousOn_phiThree`, `phiThree_pos`,
  `integral_sphere_coordTwo_mul_inv_norm_eq`, `integral_sphere_coordTwo_cap_mul_inv_norm_eq`,
  `integral_phiThree_mass_and_moment`, `monotoneOn_phiThree_left`.

## Source correspondence

* `main.tex` (`arXiv:2111.02618v1`):
  - Section 2, full-gradient Schwarz–Pick estimate (lines 579–582):
    `abs_poissonGradMultiplier_le_four`, `integral_mul_genPoissonKernel_three_eq_mobius`,
    `integral_poissonGradMultiplier_mul_genPoissonKernel_three_eq_mobius`,
    `exists_linearIsometryEquiv_map_eq_single_two`, `phiThree`, `phiThree_def`,
    `continuousOn_phiThree`, `phiThree_pos`, `integral_sphere_coordTwo_mul_inv_norm_eq`,
    `integral_sphere_coordTwo_cap_mul_inv_norm_eq`, `integral_phiThree_mass_and_moment`,
    `monotoneOn_phiThree_left`.

## Formalization Notes

None.
-/

public section

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_02618

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "μ₃" => TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

section ThreeDimSliceKernel

/-- Uniform bound `|poissonGradMultiplier x w y| ≤ 4` for `x ∈ ball (0 : E) 1`,
`y ∈ sphere (0 : E) 1`, and unit vectors `w : E` (`‖w‖ = 1`) in any real inner product space `E`. -/
theorem abs_poissonGradMultiplier_le_four {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y w : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) (hw : ‖w‖ = 1) :
    |poissonGradMultiplier x w y| ≤ 4 := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  set u := x - y
  have hu_low : 1 - ‖x‖ ≤ ‖u‖ := by
    simpa only [hy1, norm_sub_rev] using norm_sub_norm_le y x
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (sub_pos.mpr hx1) hu_low
  have hu2_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
  have hy_sub : y = x - u := by dsimp [u]; abel
  have h1x2 : 1 - ‖x‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪x, u⟫ := by
    have hnorm_y : ‖y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, u⟫ + ‖u‖ ^ 2 := by
      rw [hy_sub, norm_sub_sq_real]
    rw [hy1, one_pow] at hnorm_y
    linarith
  set c : ℝ := (2 * ‖x‖ ^ 2 - 2 - ‖u‖ ^ 2) / ‖u‖ ^ 2
  set v : E := x - (⟪x, u⟫ / ‖u‖ ^ 2) • u
  have hv_orth : ⟪u, v⟫ = 0 := by
    dsimp only [v]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hu2_pos.ne', real_inner_comm u x, sub_self]
  have hv_norm_sq : ‖v‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, u⟫ ^ 2 / ‖u‖ ^ 2 := by
    dsimp only [v]
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm u x]
    field_simp [hu2_pos.ne']
    ring
  have hmult_eq : poissonGradMultiplier x w y = ⟪c • u - (2 : ℝ) • v, w⟫ := by
    rw [poissonGradMultiplier_def, inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left]
    have hxw : ⟪x, w⟫ = ⟪v, w⟫ + (⟪x, u⟫ / ‖u‖ ^ 2) * ⟪u, w⟫ := by
      dsimp only [v]
      rw [inner_sub_left, real_inner_smul_left]
      ring
    rw [← inner_sub_left x y w]
    change -2 * ⟪x, w⟫ - 3 * (1 - ‖x‖ ^ 2) * ⟪u, w⟫ / ‖u‖ ^ 2 = c * ⟪u, w⟫ - 2 * ⟪v, w⟫
    rw [hxw]
    dsimp only [c]
    field_simp [hu2_pos.ne']
    linear_combination -⟪u, w⟫ * h1x2
  have hvec_norm_sq :
      ‖c • u - (2 : ℝ) • v‖ ^ 2 = 3 * (1 - ‖x‖ ^ 2) ^ 2 / ‖u‖ ^ 2 + 2 * (3 - ‖x‖ ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      hv_orth, hv_norm_sq]
    have h2xu : 2 * ⟪x, u⟫ = ‖u‖ ^ 2 - 1 + ‖x‖ ^ 2 := by linarith [h1x2]
    dsimp only [c]
    field_simp [hu2_pos.ne']
    linear_combination (2 * ⟪x, u⟫ + (‖u‖ ^ 2 - 1 + ‖x‖ ^ 2)) * (-h2xu)
  have hdiv_le : (1 - ‖x‖ ^ 2) ^ 2 / ‖u‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
    have h1x_pos : 0 < 1 - ‖x‖ := sub_pos.mpr hx1
    have hu_sq_ge : (1 - ‖x‖) ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ h1x_pos.le hu_low 2
    rw [div_le_iff₀ hu2_pos]
    have hfactor : (1 - ‖x‖ ^ 2) ^ 2 = (1 + ‖x‖) ^ 2 * (1 - ‖x‖) ^ 2 := by ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left hu_sq_ge (sq_nonneg _)
  have hvec_sq_le : ‖c • u - (2 : ℝ) • v‖ ^ 2 ≤ 16 := by
    rw [hvec_norm_sq]
    have h1 : 3 * (1 - ‖x‖ ^ 2) ^ 2 / ‖u‖ ^ 2 ≤ 3 * (1 + ‖x‖) ^ 2 := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdiv_le zero_le_three
    nlinarith [norm_nonneg x]
  have hcs : |poissonGradMultiplier x w y| ≤ ‖c • u - (2 : ℝ) • v‖ := by
    rw [hmult_eq]
    simpa only [hw, mul_one] using abs_real_inner_le_norm (c • u - (2 : ℝ) • v) w
  have hsq : |poissonGradMultiplier x w y| ^ 2 ≤ 4 ^ 2 := by
    nlinarith [abs_nonneg (poissonGradMultiplier x w y)]
  nlinarith [abs_nonneg (poissonGradMultiplier x w y)]

/-- Integrability on `𝕊²` of `poissonGradMultiplier x w y * genPoissonKernel 1 (3 / 2) x y * g y`
against `uniformSphereMeasure` for `x ∈ ball 0 1`, unit `w`, and integrable `g`. -/
theorem integrable_poissonGradMultiplier_mul_genPoissonKernel_mul_three
    {x : E₃} (hx : x ∈ ball 0 1) {w : E₃} (hw : ‖w‖ = 1)
    {g : S² → ℝ} (hg : Integrable g μ₃) :
    Integrable (fun y : S² ↦ poissonGradMultiplier x w (y : E₃) *
      genPoissonKernel 1 (3 / 2) x (y : E₃) * g y) μ₃ := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hmult_cont : Continuous fun y : S² ↦ poissonGradMultiplier x w (y : E₃) := by
    have hne : ∀ y : S², ‖x - (y : E₃)‖ ^ 2 ≠ 0 := fun y ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦
        lt_irrefl (1 : ℝ) (by rw [h, norm_eq_of_mem_sphere y] at hx1; exact hx1)))
    simp only [poissonGradMultiplier_def]
    refine Continuous.sub continuous_const (Continuous.div ?_ ?_ hne)
    · fun_prop
    · fun_prop
  simpa only [mul_assoc] using (integrable_genPoissonKernel_mul 1 (3 / 2) hx hg).bdd_mul
    hmult_cont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ abs_poissonGradMultiplier_le_four hx y.2 hw)

private lemma sub_realBallMobius_of_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : x ∈ ball (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) :
    x - realBallMobius x y = ((1 - ‖x‖ ^ 2) / ‖x - y‖ ^ 2) • (y - x) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have hden : realBallMobiusDenom x y = ‖x - y‖ ^ 2 := by
    rw [realBallMobiusDenom_eq_add_norm_sub_sq, hy1, one_pow, sub_self, mul_zero, zero_add]
  have hd_pos : 0 < ‖x - y‖ := by
    have hle : 1 - ‖x‖ ≤ ‖x - y‖ := by
      simpa only [hy1, norm_sub_rev] using norm_sub_norm_le y x
    linarith
  have hd2_ne : ‖x - y‖ ^ 2 ≠ 0 := (sq_pos_of_pos hd_pos).ne'
  rw [realBallMobius_def, hden, norm_sub_rev y x]
  have h1 : (‖x - y‖ ^ 2)⁻¹ • (‖x - y‖ ^ 2 • x - (1 - ‖x‖ ^ 2) • (y - x)) =
      x - ((1 - ‖x‖ ^ 2) / ‖x - y‖ ^ 2) • (y - x) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hd2_ne, one_smul, smul_smul, div_eq_inv_mul,
      mul_comm (‖x - y‖ ^ 2)⁻¹]
  rw [h1]
  abel

private lemma poissonGradMultiplier_realBallMobius_of_mem_sphere {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E} (hx : x ∈ ball (0 : E) 1)
    (hy : y ∈ sphere (0 : E) 1) (w : E) :
    poissonGradMultiplier x w (realBallMobius x y) = ⟪x, w⟫ - 3 * ⟪y, w⟫ := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hd_pos : 0 < ‖x - y‖ := by
    have hle : 1 - ‖x‖ ≤ ‖x - y‖ := by
      simpa only [hy1, norm_sub_rev] using norm_sub_norm_le y x
    linarith
  rw [norm_sub_rev] at hd_pos
  have hsub := sub_realBallMobius_of_mem_sphere hx hy
  rw [poissonGradMultiplier_def, hsub, norm_smul,
    Real.norm_of_nonneg (div_nonneg h1x2.le (sq_nonneg _)), norm_sub_rev,
    real_inner_smul_left, inner_sub_left]
  field_simp [h1x2.ne', hd_pos.ne']
  ring

/-- Möbius sphere change-of-variables formula on `𝕊²` converting the harmonic Poisson integral
against `genPoissonKernel 1 (3 / 2) x y` into an integral against `‖x - η‖⁻¹`. -/
theorem integral_mul_genPoissonKernel_three_eq_mobius {x : E₃} (hx : x ∈ ball 0 1)
    (g : S² → ℝ) :
    ∫ y : S², g y * genPoissonKernel 1 (3 / 2) x (y : E₃) ∂μ₃ =
      ∫ η : S², g (realBallMobiusSphere hx η) * ‖x - (η : E₃)‖⁻¹ ∂μ₃ := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hd3 : 1 ≤ Module.finrank ℝ E₃ := by simp
  let ψ : S² → ℝ := fun η ↦ g (realBallMobiusSphere hx η) * ‖x - (η : E₃)‖⁻¹
  have hcov := integral_comp_realBallMobiusSphere_mul_genPoissonKernel hd3 hx ψ
  rw [finrank_euclideanSpace_fin] at hcov
  norm_num at hcov
  rw [hcov]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [ψ]
  have hinv : realBallMobiusSphere hx (realBallMobiusSphere hx y) = y := by
    rw [← realBallMobiusSphere_symm hx]
    exact (realBallMobiusSphere hx).symm_apply_apply y
  rw [hinv, mul_assoc]
  refine congrArg (g y * ·) ?_
  have hy1 : ‖(y : E₃)‖ = 1 := norm_eq_of_mem_sphere y
  have hd_pos : 0 < ‖x - (y : E₃)‖ := by
    have hle : 1 - ‖x‖ ≤ ‖x - (y : E₃)‖ := by
      simpa only [hy1, norm_sub_rev] using norm_sub_norm_le (y : E₃) x
    linarith
  have hd_rev : 0 < ‖(y : E₃) - x‖ := by rwa [norm_sub_rev] at hd_pos
  have hsub := sub_realBallMobius_of_mem_sphere hx y.2
  have hnorm_φ : ‖x - (realBallMobiusSphere hx y : E₃)‖ = (1 - ‖x‖ ^ 2) / ‖x - (y : E₃)‖ := by
    rw [realBallMobiusSphere_apply, hsub, norm_smul,
      Real.norm_of_nonneg (div_nonneg h1x2.le (sq_nonneg _)), norm_sub_rev]
    field_simp [hd_rev.ne']
  rw [genPoissonKernel_def, genPoissonKernel_def, Real.rpow_one,
    show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    show (2 : ℝ) * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast, hnorm_φ]
  field_simp [h1x2.ne', hd_pos.ne']
  norm_cast

/-- Möbius sphere change-of-variables formula on `𝕊²` for the weighted gradient multiplier
integral `∫ y, poissonGradMultiplier x w y * genPoissonKernel 1 (3 / 2) x y * g y`. -/
theorem integral_poissonGradMultiplier_mul_genPoissonKernel_three_eq_mobius
    {x : E₃} (hx : x ∈ ball 0 1) (w : E₃) (g : S² → ℝ) :
    ∫ y : S², poissonGradMultiplier x w (y : E₃) *
      genPoissonKernel 1 (3 / 2) x (y : E₃) * g y ∂μ₃ =
      ∫ η : S², (⟪x, w⟫ - 3 * ⟪(η : E₃), w⟫) *
        g (realBallMobiusSphere hx η) * ‖x - (η : E₃)‖⁻¹ ∂μ₃ := by
  have hrew : (fun y : S² ↦ poissonGradMultiplier x w (y : E₃) *
      genPoissonKernel 1 (3 / 2) x (y : E₃) * g y) =
      fun y : S² ↦ (poissonGradMultiplier x w (y : E₃) * g y) *
        genPoissonKernel 1 (3 / 2) x (y : E₃) := by
    ext y; ring
  rw [hrew, integral_mul_genPoissonKernel_three_eq_mobius hx]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  rw [realBallMobiusSphere_apply, poissonGradMultiplier_realBallMobius_of_mem_sphere hx η.2 w]

/-- Every unit vector `e : EuclideanSpace ℝ (Fin 3)` is mapped to the third coordinate unit
vector `EuclideanSpace.single (2 : Fin 3) 1` by a linear isometry equivalence. -/
theorem exists_linearIsometryEquiv_map_eq_single_two {e : E₃} (he : ‖e‖ = 1) :
    ∃ R : E₃ ≃ₗᵢ[ℝ] E₃, R e = EuclideanSpace.single (2 : Fin 3) 1 := by
  let b₂ : E₃ := EuclideanSpace.single (2 : Fin 3) 1
  have hb₂ : ‖b₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    change √(‖(Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 0‖ ^ 2 +
      ‖(Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 1‖ ^ 2 +
      ‖(Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) 2‖ ^ 2) = 1
    simp
  by_cases heb : e = b₂
  · exact ⟨LinearIsometryEquiv.refl ℝ E₃, by simp [heb, b₂]⟩
  · set u : E₃ := e - b₂
    have hu : u ≠ 0 := sub_ne_zero.mpr heb
    have horth : e + b₂ ∈ (ℝ ∙ u)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      dsimp only [u]
      rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm b₂ e, he, hb₂]
      ring
    let R : E₃ ≃ₗᵢ[ℝ] E₃ := (ℝ ∙ u)ᗮ.reflection
    have hR_add : R (e + b₂) = e + b₂ := Submodule.reflection_mem_subspace_eq_self horth
    have hR_sub : R u = -u :=
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
        (Submodule.le_orthogonal_orthogonal (ℝ ∙ u) (Submodule.mem_span_singleton_self u))
    refine ⟨R, ?_⟩
    have hsum_eq : (e + b₂) + u = (2 : ℝ) • e := by
      dsimp only [u]; module
    have hrhs_eq : (e + b₂) + (-u) = (2 : ℝ) • b₂ := by
      dsimp only [u]; module
    have h2e : (2 : ℝ) • R e = (2 : ℝ) • b₂ := by
      rw [← map_smul, ← hsum_eq, map_add, hR_add, hR_sub, hrhs_eq]
    exact smul_right_injective E₃ two_ne_zero h2e

private lemma integral_uniformSphereMeasure_three_eq_slice {G : S² → ℝ} (hG : Integrable G μ₃) :
    ∫ ω : S², G ω ∂μ₃ =
      (1 / 2) * ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          G (MeasureTheory.sphereSlice ζ s)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  have htot : (volume : Measure E₃).toSphere.real univ =
      2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real univ := by
    have hs := MeasureTheory.toSphere_real_univ_fin_succ 1
    have hcos : ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ 1 = 2 := by
      simp only [pow_one, integral_cos, neg_div, Real.sin_neg, Real.sin_pi_div_two]
      norm_num
    simpa only [hcos] using hs
  have h2_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real univ := by
    have hvol := TauCeti.volume_real_unitBall_pos 2
    rw [Measure.real_def, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real_def]
    positivity
  have h3_pos : 0 < (volume : Measure E₃).toSphere.real univ := by linarith
  have huniv3 :
      (((volume : Measure E₃).toSphere univ)⁻¹).toReal =
        ((volume : Measure E₃).toSphere.real univ)⁻¹ := by
    rw [ENNReal.toReal_inv, Measure.real_def]
  have huniv2 :
      (((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere univ)⁻¹).toReal =
        ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real univ)⁻¹ := by
    rw [ENNReal.toReal_inv, Measure.real_def]
  have hG_toSphere : Integrable G (volume : Measure E₃).toSphere := by
    rw [TauCeti.Probability.uniformSphereMeasure_def] at hG
    have hsm := hG.smul_measure (measure_ne_top (volume : Measure E₃).toSphere univ)
    rw [smul_smul, ENNReal.mul_inv_cancel
      (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _), one_smul] at hsm
    exact hsm
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul, huniv3,
    MeasureTheory.integral_toSphere_fin_succ_real 1 hG_toSphere]
  simp_rw [pow_one, TauCeti.Probability.uniformSphereMeasure_def,
    integral_smul_measure, smul_eq_mul, huniv2]
  have hpull : ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s *
      (((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real univ)⁻¹ *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, G (MeasureTheory.sphereSlice ζ s)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) =
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real univ)⁻¹ *
        ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, G (MeasureTheory.sphereSlice ζ s)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext s; ring
  rw [hpull, htot]
  field_simp [h2_pos.ne']

/-- Azimuthal average `Φ_x(t)` of `‖x - η‖⁻¹` over the horizontal latitude circle `η 2 = t` on
`𝕊²` for `x ∈ EuclideanSpace ℝ (Fin 3)` and `t ∈ [-1, 1]`. -/
noncomputable def phiThree (x : E₃) (t : ℝ) : ℝ :=
  ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    (1 + ‖x‖ ^ 2 - 2 * x 2 * t -
      2 * Real.sqrt (1 - t ^ 2) *
        ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫) ^
      (-(1 / 2 : ℝ))
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `phiThree`. -/
theorem phiThree_def (x : E₃) (t : ℝ) :
    phiThree x t =
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (1 + ‖x‖ ^ 2 - 2 * x 2 * t -
          2 * Real.sqrt (1 - t ^ 2) *
            ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫) ^
          (-(1 / 2 : ℝ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  rfl

private lemma norm_sq_euclideanDropLast_two_add_sq (x : E₃) :
    ‖MeasureTheory.euclideanDropLast 2 x‖ ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    MeasureTheory.euclideanDropLast_apply, Fin.castSucc_zero, Fin.castSucc_one, star_trivial]
  ring

private lemma phiThree_base_ge_one_sub_norm_sq (x : E₃) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (1 - ‖x‖) ^ 2 ≤
      1 + ‖x‖ ^ 2 - 2 * x 2 * t -
        2 * Real.sqrt (1 - t ^ 2) *
          ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫ := by
  let v := MeasureTheory.euclideanDropLast 2 x
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t
  have hζ1 : ‖(ζ : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere ζ
  have hcs : ⟪v, (ζ : EuclideanSpace ℝ (Fin 2))⟫ ≤ ‖v‖ := by
    simpa only [hζ1, mul_one] using real_inner_le_norm v (ζ : EuclideanSpace ℝ (Fin 2))
  have hnorm : ‖v‖ ^ 2 + x.ofLp 2 ^ 2 = ‖x‖ ^ 2 :=
    norm_sq_euclideanDropLast_two_add_sq x
  have hcs2 : (x.ofLp 2 * t + ‖v‖ * Real.sqrt (1 - t ^ 2)) ^ 2 ≤ ‖x‖ ^ 2 := by
    have hnonneg : 0 ≤ (x.ofLp 2 * Real.sqrt (1 - t ^ 2) - ‖v‖ * t) ^ 2 := sq_nonneg _
    calc
      (x.ofLp 2 * t + ‖v‖ * Real.sqrt (1 - t ^ 2)) ^ 2
          ≤ (x.ofLp 2 * t + ‖v‖ * Real.sqrt (1 - t ^ 2)) ^ 2 +
              (x.ofLp 2 * Real.sqrt (1 - t ^ 2) - ‖v‖ * t) ^ 2 := by linarith
      _ = (‖v‖ ^ 2 + x.ofLp 2 ^ 2) * (Real.sqrt (1 - t ^ 2) ^ 2 + t ^ 2) := by ring
      _ = ‖x‖ ^ 2 := by rw [hnorm, hsq]; ring
  have hlin_cs : x.ofLp 2 * t + ‖v‖ * Real.sqrt (1 - t ^ 2) ≤ ‖x‖ := by
    nlinarith [norm_nonneg x]
  have hmul : 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : EuclideanSpace ℝ (Fin 2))⟫ ≤
      2 * Real.sqrt (1 - t ^ 2) * ‖v‖ :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  change (1 - ‖x‖) ^ 2 ≤ 1 + ‖x‖ ^ 2 - 2 * x.ofLp 2 * t -
    2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : EuclideanSpace ℝ (Fin 2))⟫
  nlinarith

/-- Continuity of `phiThree x` on `[-1, 1]` for every
`x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem continuousOn_phiThree {x : E₃} (hx : x ∈ ball 0 1) :
    ContinuousOn (phiThree x) (Icc (-1 : ℝ) 1) := by
  have h1x : 0 < 1 - ‖x‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  let base : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ := fun t ζ ↦
    max ((1 - ‖x‖) ^ 2 / 2)
      (1 + ‖x‖ ^ 2 - 2 * x 2 * t -
        2 * Real.sqrt (1 - t ^ 2) *
          ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫)
  have hbase_pos : ∀ t ζ, 0 < base t ζ := fun t ζ ↦
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hclamp_cont : Continuous fun t : ℝ ↦
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (base t ζ) ^ (-(1 / 2 : ℝ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ ↦ ((1 - ‖x‖) ^ 2 / 2) ^ (-(1 / 2 : ℝ))) ?_ ?_ (integrable_const _) ?_
    · intro t
      exact (Continuous.rpow_const (by fun_prop)
        fun ζ ↦ Or.inl (hbase_pos t ζ).ne').aestronglyMeasurable
    · intro t
      refine ae_of_all _ fun ζ ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hbase_pos t ζ).le _)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_left _ _) (by norm_num)
    · refine ae_of_all _ fun ζ ↦ ?_
      exact Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (hbase_pos t ζ).ne'
  refine hclamp_cont.continuousOn.congr fun t ht ↦ ?_
  rw [phiThree_def]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  have hge := phiThree_base_ge_one_sub_norm_sq x ht ζ
  dsimp only [base] at hge ⊢
  rw [max_eq_right (by linarith [sq_nonneg (1 - ‖x‖)])]

/-- Strict positivity `0 < phiThree x t` for `x ∈ ball 0 1` and `t ∈ [-1, 1]`. -/
theorem phiThree_pos {x : E₃} (hx : x ∈ ball 0 1) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 < phiThree x t := by
  have h1x : 0 < 1 - ‖x‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  have hlow : ∀ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (1 + ‖x‖ ^ 2 + 2 + 2 * ‖MeasureTheory.euclideanDropLast 2 x‖) ^ (-(1 / 2 : ℝ)) ≤
        (1 + ‖x‖ ^ 2 - 2 * x 2 * t -
          2 * Real.sqrt (1 - t ^ 2) *
            ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫) ^
          (-(1 / 2 : ℝ)) := fun ζ ↦ by
    have hbase := phiThree_base_ge_one_sub_norm_sq x ht ζ
    have h1t_le : 1 - t ^ 2 ≤ 1 := by linarith [sq_nonneg t]
    have hsq_le : Real.sqrt (1 - t ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt h1t_le).trans_eq Real.sqrt_one
    have hζ1 : ‖(ζ : EuclideanSpace ℝ (Fin 2))‖ = 1 := norm_eq_of_mem_sphere ζ
    have habs_in : |⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫| ≤
        ‖MeasureTheory.euclideanDropLast 2 x‖ := by
      simpa only [hζ1, mul_one] using
        abs_real_inner_le_norm (MeasureTheory.euclideanDropLast 2 x) (ζ : EuclideanSpace ℝ (Fin 2))
    have hx2_le : |x 2| ≤ 1 := by
      have h1 : |x 2| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
      linarith [mem_ball_zero_iff.mp hx]
    have hub : 1 + ‖x‖ ^ 2 - 2 * x 2 * t -
        2 * Real.sqrt (1 - t ^ 2) *
          ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫ ≤
        1 + ‖x‖ ^ 2 + 2 + 2 * ‖MeasureTheory.euclideanDropLast 2 x‖ := by
      nlinarith [abs_le.mp habs_in, abs_le.mp hx2_le, Real.sqrt_nonneg (1 - t ^ 2), ht.1, ht.2,
        norm_nonneg (MeasureTheory.euclideanDropLast 2 x)]
    have hden_pos : 0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t -
        2 * Real.sqrt (1 - t ^ 2) *
          ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫ := by
      dsimp only at hbase
      linarith [sq_pos_of_pos h1x]
    exact Real.rpow_le_rpow_of_nonpos hden_pos hub (by norm_num)
  have hint_pos :
      0 < ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (1 + ‖x‖ ^ 2 + 2 + 2 * ‖MeasureTheory.euclideanDropLast 2 x‖) ^ (-(1 / 2 : ℝ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
    rw [integral_const]
    simp only [MeasureTheory.probReal_univ, one_smul]
    have hbase_pos : 0 < 1 + ‖x‖ ^ 2 + 2 + 2 * ‖MeasureTheory.euclideanDropLast 2 x‖ := by
      have hx2_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
      have hv_nn : 0 ≤ ‖MeasureTheory.euclideanDropLast 2 x‖ :=
        norm_nonneg (MeasureTheory.euclideanDropLast 2 x)
      linarith
    exact Real.rpow_pos_of_pos hbase_pos _
  rw [phiThree_def]
  refine lt_of_lt_of_le hint_pos (integral_mono (integrable_const _) ?_ hlow)
  exact Integrable.of_bound
    ((Continuous.rpow_const (by fun_prop) fun ζ ↦
      Or.inl (by linarith [phiThree_base_ge_one_sub_norm_sq x ht ζ,
        sq_pos_of_pos h1x])).aestronglyMeasurable)
    (((1 - ‖x‖) ^ 2) ^ (-(1 / 2 : ℝ)))
    (ae_of_all _ fun ζ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg
        (by linarith [phiThree_base_ge_one_sub_norm_sq x ht ζ, sq_pos_of_pos h1x]) _)]
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos h1x)
        (phiThree_base_ge_one_sub_norm_sq x ht ζ) (by norm_num))

private lemma norm_sub_sphereSlice_sq (x : E₃)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {s : ℝ}
    (hs : s ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    ‖x - (MeasureTheory.sphereSlice ζ s : E₃)‖ ^ 2 =
      1 + ‖x‖ ^ 2 - 2 * x 2 * Real.sin s -
        2 * Real.sqrt (1 - Real.sin s ^ 2) *
          ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫ := by
  have hy1 : ‖(MeasureTheory.sphereSlice ζ s : E₃)‖ = 1 :=
    norm_eq_of_mem_sphere (MeasureTheory.sphereSlice ζ s)
  have hcos_nn : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩
  have hcos_sq : Real.cos s = Real.sqrt (1 - Real.sin s ^ 2) := by
    rw [← Real.cos_sq', Real.sqrt_sq hcos_nn]
  have hc0 :
      (MeasureTheory.sphereSlice ζ s : E₃) 0 = Real.cos s * (ζ : EuclideanSpace ℝ (Fin 2)) 0 :=
    MeasureTheory.sphereSlice_castSucc ζ s 0
  have hc1 :
      (MeasureTheory.sphereSlice ζ s : E₃) 1 = Real.cos s * (ζ : EuclideanSpace ℝ (Fin 2)) 1 :=
    MeasureTheory.sphereSlice_castSucc ζ s 1
  have hc2 : (MeasureTheory.sphereSlice ζ s : E₃) 2 = Real.sin s :=
    MeasureTheory.sphereSlice_last ζ s
  have hinner : ⟪x, (MeasureTheory.sphereSlice ζ s : E₃)⟫ =
      Real.cos s * ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫ +
        x 2 * Real.sin s := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      MeasureTheory.euclideanDropLast_apply, Fin.castSucc_zero, Fin.castSucc_one, star_trivial]
    change (MeasureTheory.sphereSlice ζ s : E₃) 0 * x 0 +
      (MeasureTheory.sphereSlice ζ s : E₃) 1 * x 1 +
      (MeasureTheory.sphereSlice ζ s : E₃) 2 * x 2 =
      Real.cos s * ((ζ : EuclideanSpace ℝ (Fin 2)) 0 * x 0 +
        (ζ : EuclideanSpace ℝ (Fin 2)) 1 * x 1) + x 2 * Real.sin s
    rw [hc0, hc1, hc2]
    ring
  rw [norm_sub_sq_real, hy1, one_pow, hinner, hcos_sq]
  ring

private lemma inv_norm_sub_sphereSlice_eq {x : E₃} (hx : x ∈ ball 0 1)
    (ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) {s : ℝ}
    (hs : s ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    ‖x - (MeasureTheory.sphereSlice ζ s : E₃)‖⁻¹ =
      (1 + ‖x‖ ^ 2 - 2 * x 2 * Real.sin s -
        2 * Real.sqrt (1 - Real.sin s ^ 2) *
          ⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫) ^
        (-(1 / 2 : ℝ)) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy1 : ‖(MeasureTheory.sphereSlice ζ s : E₃)‖ = 1 :=
    norm_eq_of_mem_sphere (MeasureTheory.sphereSlice ζ s)
  have hd_pos : 0 < ‖x - (MeasureTheory.sphereSlice ζ s : E₃)‖ := by
    have hle : 1 - ‖x‖ ≤ ‖x - (MeasureTheory.sphereSlice ζ s : E₃)‖ := by
      simpa only [hy1, norm_sub_rev] using
        norm_sub_norm_le (MeasureTheory.sphereSlice ζ s : E₃) x
    linarith
  rw [← norm_sub_sphereSlice_sq x ζ hs, Real.rpow_neg (sq_nonneg _),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hd_pos.le]

/-- Sphere disintegration identity on `𝕊²` reducing `∫ η, F (η 2) * ‖x - η‖⁻¹` to the
one-dimensional interval integral `(1 / 2) * ∫ t in (-1)..1, F t * phiThree x t`. -/
theorem integral_sphere_coordTwo_mul_inv_norm_eq {x : E₃} (hx : x ∈ ball 0 1)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1 : ℝ) 1)) :
    ∫ η : S², F ((η : E₃) 2) * ‖x - (η : E₃)‖⁻¹ ∂μ₃ =
      (1 / 2) * ∫ t in (-1 : ℝ)..1, F t * phiThree x t := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hint : Integrable (fun η : S² ↦ F ((η : E₃) 2) * ‖x - (η : E₃)‖⁻¹) μ₃ := by
    have hmaps : ∀ η : S², (η : E₃) 2 ∈ Icc (-1 : ℝ) 1 := fun η ↦ by
      have h1 : |(η : E₃) 2| ≤ 1 := by
        simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere η] using PiLp.norm_apply_le (η : E₃) 2
      exact abs_le.mp h1
    have hne : ∀ η : S², ‖x - (η : E₃)‖ ≠ 0 := fun η ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦
        lt_irrefl (1 : ℝ) (by rw [h, norm_eq_of_mem_sphere η] at hx1; exact hx1))
    have hcont : Continuous fun η : S² ↦ F ((η : E₃) 2) * ‖x - (η : E₃)‖⁻¹ :=
      (hF.comp_continuous (by fun_prop) hmaps).mul (Continuous.inv₀ (by fun_prop) hne)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable M (ae_of_all _ fun η ↦ hM η (mem_univ _))
  rw [integral_uniformSphereMeasure_three_eq_slice hint]
  congr 1
  have hcongr_s : EqOn
      (fun s : ℝ ↦ Real.cos s *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          F ((MeasureTheory.sphereSlice ζ s : E₃) 2) *
            ‖x - (MeasureTheory.sphereSlice ζ s : E₃)‖⁻¹
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
      (fun s : ℝ ↦ (F (Real.sin s) * phiThree x (Real.sin s)) * Real.cos s)
      (uIcc (-Real.pi / 2) (Real.pi / 2)) := fun s hs ↦ by
    dsimp only
    have hs' : s ∈ Icc (-Real.pi / 2) (Real.pi / 2) := by
      rwa [uIcc_of_le (by linarith [Real.pi_pos])] at hs
    have hzeta : (∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        F ((MeasureTheory.sphereSlice ζ s : E₃) 2) *
          ‖x - (MeasureTheory.sphereSlice ζ s : E₃)‖⁻¹
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) =
        F (Real.sin s) * phiThree x (Real.sin s) := by
      have hlast : ∀ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (MeasureTheory.sphereSlice ζ s : E₃) 2 = Real.sin s :=
        fun ζ ↦ MeasureTheory.sphereSlice_last ζ s
      simp_rw [hlast, inv_norm_sub_sphereSlice_eq hx _ hs']
      rw [integral_const_mul, phiThree_def]
    rw [hzeta]
    ring
  rw [intervalIntegral.integral_congr hcongr_s]
  have hmaps_sin : MapsTo Real.sin (uIcc (-Real.pi / 2) (Real.pi / 2)) (Icc (-1 : ℝ) 1) :=
    fun s _ ↦ ⟨Real.neg_one_le_sin s, Real.sin_le_one s⟩
  have hcont_prod : ContinuousOn (fun t ↦ F t * phiThree x t) (Icc (-1 : ℝ) 1) :=
    fun t ht ↦ (hF t ht).mul (continuousOn_phiThree hx t ht)
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := Real.sin) (f' := Real.cos) (g := fun t ↦ F t * phiThree x t)
    (fun s _ ↦ Real.hasDerivAt_sin s) Real.continuous_cos.continuousOn
    (hcont_prod.mono hmaps_sin.image_subset)
  have hsin_lo : Real.sin (-Real.pi / 2) = -1 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  rw [hsin_lo, Real.sin_pi_div_two] at hsub
  exact hsub

/-- Spherical-cap disintegration identity on `𝕊²` reducing the integral of
`W (η 2) * 1_{c < η 2} * ‖x - η‖⁻¹` to `(1 / 2) * ∫ t in c..1, W t * phiThree x t`. -/
theorem integral_sphere_coordTwo_cap_mul_inv_norm_eq {x : E₃} (hx : x ∈ ball 0 1)
    {W : ℝ → ℝ} (hW : ContinuousOn W (Icc (-1 : ℝ) 1)) {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    ∫ η : S², W ((η : E₃) 2) *
        {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η *
        ‖x - (η : E₃)‖⁻¹ ∂μ₃ =
      (1 / 2) * ∫ t in c..1, W t * phiThree x t := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hmeas_set : MeasurableSet {η : S² | c < (η : E₃) 2} :=
    isOpen_lt continuous_const (by fun_prop) |>.measurableSet
  have hmaps_coord : ∀ η : S², (η : E₃) 2 ∈ Icc (-1 : ℝ) 1 := fun η ↦ by
    have h1 : |(η : E₃) 2| ≤ 1 := by
      simpa [Real.norm_eq_abs, norm_eq_of_mem_sphere η] using PiLp.norm_apply_le (η : E₃) 2
    exact abs_le.mp h1
  have hne_norm : ∀ η : S², ‖x - (η : E₃)‖ ≠ 0 := fun η ↦
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦
      lt_irrefl (1 : ℝ) (by rw [h, norm_eq_of_mem_sphere η] at hx1; exact hx1))
  have hcont_int : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc (-1 : ℝ) 1) →
      Integrable (fun η : S² ↦ F ((η : E₃) 2) * ‖x - (η : E₃)‖⁻¹) μ₃ := fun {F} hF ↦ by
    have hcont : Continuous fun η : S² ↦ F ((η : E₃) 2) * ‖x - (η : E₃)‖⁻¹ :=
      (hF.comp_continuous (by fun_prop) hmaps_coord).mul (Continuous.inv₀ (by fun_prop) hne_norm)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable B (ae_of_all _ fun η ↦ hB η (mem_univ _))
  have hint_cap_of : ∀ {V : ℝ → ℝ}, ContinuousOn V (Icc (-1 : ℝ) 1) →
      Integrable (fun η : S² ↦ V ((η : E₃) 2) *
        {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η *
        ‖x - (η : E₃)‖⁻¹) μ₃ := fun {V} hV ↦ by
    have hrew : (fun η : S² ↦ V ((η : E₃) 2) *
        {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η *
        ‖x - (η : E₃)‖⁻¹) =
        {η : S² | c < (η : E₃) 2}.indicator
          (fun η : S² ↦ V ((η : E₃) 2) * ‖x - (η : E₃)‖⁻¹) := by
      ext η; by_cases hη : η ∈ {η : S² | c < (η : E₃) 2} <;> simp [hη]
    rw [hrew]
    exact (hcont_int hV).indicator hmeas_set
  have hnonneg : ∀ {V : ℝ → ℝ}, ContinuousOn V (Icc (-1 : ℝ) 1) →
      (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ V t) →
      ∫ η : S², V ((η : E₃) 2) *
          {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η *
          ‖x - (η : E₃)‖⁻¹ ∂μ₃ =
        (1 / 2) * ∫ t in c..1, V t * phiThree x t := by
    intro V hV hV_nn
    have hVphi_cont : ContinuousOn (fun t ↦ V t * phiThree x t) (Icc (-1 : ℝ) 1) :=
      fun t ht ↦ (hV t ht).mul (continuousOn_phiThree hx t ht)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hVphi_cont
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨by norm_num, by norm_num⟩)
    have hVphi_int : IntervalIntegrable (fun t ↦ V t * phiThree x t) volume (-1 : ℝ) 1 :=
      hVphi_cont.intervalIntegrable_of_Icc (by norm_num)
    have h_ind_eq :
        (fun t : ℝ ↦ V t * (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t * phiThree x t) =
          (Ioi c).indicator (fun t ↦ V t * phiThree x t) := by
      ext t; by_cases ht : c < t <;> simp [ht]
    have hcap_split :
        ∫ t in (-1 : ℝ)..1, V t * (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t * phiThree x t =
          ∫ t in c..1, V t * phiThree x t := by
      rw [h_ind_eq]
      have hphi_ind : IntervalIntegrable
          ((Ioi c).indicator (fun t ↦ V t * phiThree x t)) volume (-1 : ℝ) 1 :=
        ⟨hVphi_int.1.indicator measurableSet_Ioi, hVphi_int.2.indicator measurableSet_Ioi⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hphi_ind.mono_set (uIcc_subset_uIcc_left (by rwa [uIcc_of_le (by norm_num)])))
        (hphi_ind.mono_set (uIcc_subset_uIcc_right (by rwa [uIcc_of_le (by norm_num)])))]
      have hleft :
          ∫ t in (-1 : ℝ)..c, (Ioi c).indicator (fun t ↦ V t * phiThree x t) t = 0 := by
        rw [intervalIntegral.integral_of_le hc.1]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        simp [not_lt.mpr ht.2]
      have hright :
          ∫ t in c..1, (Ioi c).indicator (fun t ↦ V t * phiThree x t) t =
            ∫ t in c..1, V t * phiThree x t := by
        rw [intervalIntegral.integral_of_le hc.2, intervalIntegral.integral_of_le hc.2]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        simp [ht.1]
      rw [hleft, zero_add, hright]
    have htrap_err : ∀ (F : ℝ → ℝ) (a b δ : ℝ), Continuous F → 0 ≤ δ → b - a ≤ δ →
        (∀ t ∈ Icc (-1 : ℝ) 1,
          |V t * (F t - (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t) * phiThree x t| ≤
            (Icc a b).indicator (fun _ ↦ M) t) →
        |(∫ t in (-1 : ℝ)..1, (V t * F t) * phiThree x t) -
            (∫ t in c..1, V t * phiThree x t)| ≤ M * δ := by
      intro F a b δ hF hδ_nn hba hdom
      rw [← hcap_split, h_ind_eq]
      have h1 :
          (∫ t in (-1 : ℝ)..1, (V t * F t) * phiThree x t) -
            (∫ t in (-1 : ℝ)..1, (Ioi c).indicator (fun t ↦ V t * phiThree x t) t) =
            ∫ t in (-1 : ℝ)..1,
              ((V t * F t) * phiThree x t - (Ioi c).indicator (fun t ↦ V t * phiThree x t) t) :=
        (intervalIntegral.integral_sub
          (((hV.mul hF.continuousOn).mul (continuousOn_phiThree hx)).intervalIntegrable_of_Icc
            (by norm_num))
          ⟨hVphi_int.1.indicator measurableSet_Ioi, hVphi_int.2.indicator measurableSet_Ioi⟩).symm
      have hint_lhs : IntervalIntegrable
          (fun t ↦ (V t * F t) * phiThree x t - (Ioi c).indicator (fun t ↦ V t * phiThree x t) t)
          volume (-1 : ℝ) 1 :=
        (((hV.mul hF.continuousOn).mul (continuousOn_phiThree hx)).intervalIntegrable_of_Icc
          (μ := volume) (by norm_num)).sub
          ⟨hVphi_int.1.indicator measurableSet_Ioi, hVphi_int.2.indicator measurableSet_Ioi⟩
      have hc_int : IntervalIntegrable (fun _ : ℝ ↦ M) volume (-1 : ℝ) 1 :=
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ M)
          (Icc (-1 : ℝ) 1)).intervalIntegrable_of_Icc (by norm_num)
      have hmono := intervalIntegral.integral_mono_on (by norm_num)
        hint_lhs.norm ⟨hc_int.1.indicator measurableSet_Icc, hc_int.2.indicator measurableSet_Icc⟩
        fun t ht ↦ by
          have hrew_t :
              (V t * F t) * phiThree x t - (Ioi c).indicator (fun t ↦ V t * phiThree x t) t =
                V t * (F t - (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t) * phiThree x t := by
            by_cases hct : c < t <;> simp [hct, mul_sub, sub_mul]
          rw [Real.norm_eq_abs, hrew_t]
          exact hdom t ht
      have habs_le :
          |∫ t in (-1 : ℝ)..1,
            ((V t * F t) * phiThree x t - (Ioi c).indicator (fun t ↦ V t * phiThree x t) t)| ≤
            ∫ t in (-1 : ℝ)..1, (Icc a b).indicator (fun _ ↦ M) t :=
        (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans hmono
      have hbox : ∫ t in (-1 : ℝ)..1, (Icc a b).indicator (fun _ ↦ M) t ≤ M * δ := by
        rw [intervalIntegral.integral_of_le (by norm_num),
          MeasureTheory.integral_indicator measurableSet_Icc,
          MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
          Measure.restrict_apply measurableSet_Icc]
        have hsub_meas : volume (Icc a b ∩ Ioc (-1 : ℝ) 1) ≤ volume (Icc a b) :=
          measure_mono inter_subset_left
        rw [Real.volume_Icc] at hsub_meas
        have htoReal : (volume (Icc a b ∩ Ioc (-1 : ℝ) 1)).toReal ≤ δ := by
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub_meas
          rw [ENNReal.toReal_ofReal'] at h2
          exact h2.trans (max_le hba hδ_nn)
        nlinarith
      exact (congrArg abs h1).trans_le (habs_le.trans hbox)
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ := min 1 (ε / (M + 1))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
      let Fhi : ℝ → ℝ := fun t ↦ max 0 (min 1 ((t - (c - δ)) / δ))
      have hFhi_cont : Continuous Fhi := by fun_prop
      have hFhi_bdd : ∀ t : ℝ, Fhi t ∈ Icc (0 : ℝ) 1 := fun t ↦
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hFhi_ge : ∀ t : ℝ, (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t ≤ Fhi t := fun t ↦ by
        dsimp only [Fhi]
        by_cases ht : c < t
        · simp only [Set.mem_Ioi, ht, Set.indicator_of_mem]
          have h1 : 1 ≤ (t - (c - δ)) / δ := by rw [le_div_iff₀ hδ_pos]; linarith
          simp [min_eq_left h1]
        · simp only [Set.mem_Ioi, ht, not_false_eq_true, Set.indicator_of_notMem]
          exact le_max_left _ _
      have hle_sphere :
          (∫ η : S², V ((η : E₃) 2) *
            {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η *
            ‖x - (η : E₃)‖⁻¹ ∂μ₃) ≤
            ∫ η : S², (V ((η : E₃) 2) * Fhi ((η : E₃) 2)) * ‖x - (η : E₃)‖⁻¹ ∂μ₃ := by
        refine integral_mono (hint_cap_of hV) (hcont_int (hV.mul hFhi_cont.continuousOn))
          fun η ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _))
        have h_ind : {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η =
            (Ioi c).indicator (fun _ ↦ (1 : ℝ)) ((η : E₃) 2) := by
          by_cases hη : c < (η : E₃) 2 <;> simp [hη]
        rw [h_ind]
        exact mul_le_mul_of_nonneg_left (hFhi_ge _) (hV_nn _ (hmaps_coord η))
      have hFhi_eq :=
        integral_sphere_coordTwo_mul_inv_norm_eq hx (hV.mul hFhi_cont.continuousOn)
      simp only [Pi.mul_apply] at hFhi_eq
      rw [hFhi_eq] at hle_sphere
      have herr := htrap_err Fhi (c - δ) c δ hFhi_cont hδ_pos.le (by linarith) fun t ht ↦ by
        by_cases hmem : t ∈ Icc (c - δ) c
        · rw [Set.indicator_of_mem hmem, abs_mul, abs_mul, abs_of_nonneg (phiThree_pos hx ht).le]
          have h01 : |Fhi t - (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t| ≤ 1 := by
            have hnot : ¬ c < t := not_lt.mpr hmem.2
            simp only [Set.mem_Ioi, hnot, not_false_eq_true, Set.indicator_of_notMem, sub_zero]
            rw [abs_of_nonneg (hFhi_bdd t).1]; exact (hFhi_bdd t).2
          have hVM : |V t| * phiThree x t ≤ M := by
            simpa [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (phiThree_pos hx ht).le] using hM t ht
          calc
            |V t| * |Fhi t - (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t| * phiThree x t
                = (|V t| * phiThree x t) * |Fhi t - (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t| := by
                  ring
            _ ≤ M * 1 := mul_le_mul hVM h01 (abs_nonneg _) hM_nn
            _ = M := mul_one M
        · rw [Set.indicator_of_notMem hmem]
          have hzero : Fhi t - (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t = 0 := by
            rcases lt_or_ge t (c - δ) with hlt | hge
            · have hnot : ¬ c < t := by linarith
              simp only [Set.mem_Ioi, hnot, not_false_eq_true, Set.indicator_of_notMem, sub_zero]
              dsimp only [Fhi]
              exact max_eq_left ((min_le_right _ _).trans
                (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le))
            · have hgt : c < t := not_le.mp fun hle ↦ hmem ⟨hge, hle⟩
              simp only [Set.mem_Ioi, hgt, Set.indicator_of_mem, sub_eq_zero]
              dsimp only [Fhi]
              have hge1 : 1 ≤ (t - (c - δ)) / δ := by rw [le_div_iff₀ hδ_pos]; linarith
              simp [min_eq_left hge1]
          simp [hzero]
      have hMδ : (1 / 2) * (M * δ) ≤ ε := by
        have h1 : M * δ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
        have h2 : M * (ε / (M + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
        linarith
      have hhalf :
          ((1 / 2) * ∫ t in (-1 : ℝ)..1, V t * Fhi t * phiThree x t) -
            ((1 / 2) * ∫ t in c..1, V t * phiThree x t) ≤ (1 / 2) * (M * δ) := by
        nlinarith [(abs_le.mp herr).2]
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ := min 1 (ε / (M + 1))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
      let Flo : ℝ → ℝ := fun t ↦ max 0 (min 1 ((t - c) / δ))
      have hFlo_cont : Continuous Flo := by fun_prop
      have hFlo_bdd : ∀ t : ℝ, Flo t ∈ Icc (0 : ℝ) 1 := fun t ↦
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hFlo_le : ∀ t : ℝ, Flo t ≤ (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t := fun t ↦ by
        dsimp only [Flo]
        by_cases ht : c < t
        · simp only [Set.mem_Ioi, ht, Set.indicator_of_mem]
          exact max_le zero_le_one (min_le_left _ _)
        · simp only [Set.mem_Ioi, ht, not_false_eq_true, Set.indicator_of_notMem]
          exact max_le le_rfl ((min_le_right _ _).trans
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le))
      have hge_sphere :
          (∫ η : S², (V ((η : E₃) 2) * Flo ((η : E₃) 2)) * ‖x - (η : E₃)‖⁻¹ ∂μ₃) ≤
            ∫ η : S², V ((η : E₃) 2) *
              {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η *
              ‖x - (η : E₃)‖⁻¹ ∂μ₃ := by
        refine integral_mono (hcont_int (hV.mul hFlo_cont.continuousOn)) (hint_cap_of hV)
          fun η ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _))
        have h_ind : {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η =
            (Ioi c).indicator (fun _ ↦ (1 : ℝ)) ((η : E₃) 2) := by
          by_cases hη : c < (η : E₃) 2 <;> simp [hη]
        rw [h_ind]
        exact mul_le_mul_of_nonneg_left (hFlo_le _) (hV_nn _ (hmaps_coord η))
      have hFlo_eq :=
        integral_sphere_coordTwo_mul_inv_norm_eq hx (hV.mul hFlo_cont.continuousOn)
      simp only [Pi.mul_apply] at hFlo_eq
      rw [hFlo_eq] at hge_sphere
      have herr := htrap_err Flo c (c + δ) δ hFlo_cont hδ_pos.le (by linarith) fun t ht ↦ by
        by_cases hmem : t ∈ Icc c (c + δ)
        · rw [Set.indicator_of_mem hmem, abs_mul, abs_mul, abs_of_nonneg (phiThree_pos hx ht).le]
          have h01 : |(Ioi c).indicator (fun _ ↦ (1 : ℝ)) t - Flo t| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.mpr (hFlo_le t))]
            have h1 : (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t ≤ 1 := by
              by_cases hct : c < t <;> simp [hct]
            linarith [(hFlo_bdd t).1]
          have hWM : |V t| * phiThree x t ≤ M := by
            simpa [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (phiThree_pos hx ht).le] using hM t ht
          have hsym : |Flo t - (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t| ≤ 1 := by
            rwa [abs_sub_comm]
          calc
            |V t| * |Flo t - (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t| * phiThree x t
                = (|V t| * phiThree x t) * |Flo t - (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t| := by
                  ring
            _ ≤ M * 1 := mul_le_mul hWM hsym (abs_nonneg _) hM_nn
            _ = M := mul_one M
        · rw [Set.indicator_of_notMem hmem]
          have hzero : Flo t - (Ioi c).indicator (fun _ ↦ (1 : ℝ)) t = 0 := by
            rcases lt_or_ge t c with hlt | hge
            · have hnot : ¬ c < t := not_lt.mpr hlt.le
              simp only [Set.mem_Ioi, hnot, not_false_eq_true, Set.indicator_of_notMem, sub_zero]
              dsimp only [Flo]
              exact max_eq_left ((min_le_right _ _).trans
                (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le))
            · have hgt : c < t := lt_of_le_of_ne hge (Ne.symm fun h ↦ hmem ⟨hge, by linarith⟩)
              have hgt_δ : c + δ < t := not_le.mp fun hle ↦ hmem ⟨hge, hle⟩
              simp only [Set.mem_Ioi, hgt, Set.indicator_of_mem, sub_eq_zero]
              dsimp only [Flo]
              have hge1 : 1 ≤ (t - c) / δ := by rw [le_div_iff₀ hδ_pos]; linarith
              simp [min_eq_left hge1]
          simp [hzero]
      have hMδ : (1 / 2) * (M * δ) ≤ ε := by
        have h1 : M * δ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
        have h2 : M * (ε / (M + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
        linarith
      have hhalf : (1 / 2) * -(M * δ) ≤
          ((1 / 2) * ∫ t in (-1 : ℝ)..1, V t * Flo t * phiThree x t) -
            ((1 / 2) * ∫ t in c..1, V t * phiThree x t) := by
        nlinarith [(abs_le.mp herr).1]
      linarith
  let Wp : ℝ → ℝ := fun t ↦ max 0 (W t)
  let Wm : ℝ → ℝ := fun t ↦ max 0 (-W t)
  have hWp_cont : ContinuousOn Wp (Icc (-1 : ℝ) 1) :=
    fun t ht ↦ continuousWithinAt_const.max (hW t ht)
  have hWm_cont : ContinuousOn Wm (Icc (-1 : ℝ) 1) :=
    fun t ht ↦ continuousWithinAt_const.max (hW t ht).neg
  have hWp_eq := hnonneg hWp_cont (fun t _ ↦ le_max_left _ _)
  have hWm_eq := hnonneg hWm_cont (fun t _ ↦ le_max_left _ _)
  have hsplit_sphere :
      (fun η : S² ↦ W ((η : E₃) 2) *
        {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η *
        ‖x - (η : E₃)‖⁻¹) =
        fun η : S² ↦
          Wp ((η : E₃) 2) * {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η *
            ‖x - (η : E₃)‖⁻¹ -
          Wm ((η : E₃) 2) * {η : S² | c < (η : E₃) 2}.indicator (fun _ ↦ (1 : ℝ)) η *
            ‖x - (η : E₃)‖⁻¹ := by
    ext η; dsimp only [Wp, Wm]
    have hmax : max 0 (W ((η : E₃) 2)) - max 0 (-W ((η : E₃) 2)) = W ((η : E₃) 2) := by
      rcases le_total 0 (W ((η : E₃) 2)) with h0 | h0
      · rw [max_eq_right h0, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left h0, max_eq_right (by linarith), zero_sub, neg_neg]
    calc
      W ((η : E₃) 2) * _ * _ = (max 0 (W ((η : E₃) 2)) - max 0 (-W ((η : E₃) 2))) * _ * _ := by
        rw [hmax]
      _ = _ := by ring
  have hsplit_int :
      (fun t : ℝ ↦ W t * phiThree x t) =
        fun t ↦ Wp t * phiThree x t - Wm t * phiThree x t := by
    ext t; dsimp only [Wp, Wm]
    rcases le_total 0 (W t) with h0 | h0
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
  have hWp_int : IntervalIntegrable (fun t ↦ Wp t * phiThree x t) volume c 1 :=
    ((hWp_cont.mul (continuousOn_phiThree hx)).mono
      (Icc_subset_Icc hc.1 le_rfl)).intervalIntegrable_of_Icc hc.2
  have hWm_int : IntervalIntegrable (fun t ↦ Wm t * phiThree x t) volume c 1 :=
    ((hWm_cont.mul (continuousOn_phiThree hx)).mono
      (Icc_subset_Icc hc.1 le_rfl)).intervalIntegrable_of_Icc hc.2
  rw [hsplit_sphere, integral_sub (hint_cap_of hWp_cont) (hint_cap_of hWm_cont),
    hWp_eq, hWm_eq, hsplit_int, intervalIntegral.integral_sub hWp_int hWm_int]
  ring

/-- Total mass `(1 / 2) * ∫ t in (-1)..1, phiThree x t = 1` and first moment
`(1 / 2) * ∫ t in (-1)..1, t * phiThree x t = x 2 / 3` for `x ∈ ball 0 1`. -/
theorem integral_phiThree_mass_and_moment {x : E₃} (hx : x ∈ ball 0 1) :
    ((1 / 2) * ∫ t in (-1 : ℝ)..1, phiThree x t = 1) ∧
      ((1 / 2) * ∫ t in (-1 : ℝ)..1, t * phiThree x t = x 2 / 3) := by
  have hmass_sphere : ∫ η : S², (1 : ℝ) * ‖x - (η : E₃)‖⁻¹ ∂μ₃ = 1 := by
    rw [← integral_mul_genPoissonKernel_three_eq_mobius hx (fun _ ↦ 1)]
    have h0 := genPoissonIntegral_one_three_halves_const hx 1
    rw [genPoissonIntegral_def] at h0
    simpa only [one_mul, mul_one] using h0
  have hmass : (1 / 2) * ∫ t in (-1 : ℝ)..1, phiThree x t = 1 := by
    have h1 := integral_sphere_coordTwo_mul_inv_norm_eq hx
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc (-1 : ℝ) 1))
    simp only [one_mul] at h1 hmass_sphere
    linarith
  let e₂ : E₃ := EuclideanSpace.single (2 : Fin 3) 1
  have hgrad0 : ∫ y : S², poissonGradMultiplier x (-e₂) (y : E₃) *
      genPoissonKernel 1 (3 / 2) x (y : E₃) * (1 : ℝ) ∂μ₃ = 0 := by
    simpa only [mul_one] using integral_poissonGradMultiplier_mul_genPoissonKernel_three hx (-e₂)
  rw [integral_poissonGradMultiplier_mul_genPoissonKernel_three_eq_mobius hx (-e₂) (fun _ ↦ 1)]
    at hgrad0
  have hinner_eq : ∀ u : E₃, ⟪u, -e₂⟫ = -u 2 := fun u ↦ by
    rw [inner_neg_right, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e₂]
  let F : ℝ → ℝ := fun t ↦ -x 2 + 3 * t
  have hrew :
      (fun η : S² ↦ (⟪x, -e₂⟫ - 3 * ⟪(η : E₃), -e₂⟫) * (1 : ℝ) * ‖x - (η : E₃)‖⁻¹) =
        fun η : S² ↦ F ((η : E₃) 2) * ‖x - (η : E₃)‖⁻¹ := by
    ext η; dsimp only [F]; rw [hinner_eq x, hinner_eq (η : E₃)]; ring
  rw [hrew, integral_sphere_coordTwo_mul_inv_norm_eq hx (by fun_prop)] at hgrad0
  dsimp only [F] at hgrad0
  have hsplit : ∫ t in (-1 : ℝ)..1, (-x 2 + 3 * t) * phiThree x t =
      -x 2 * (∫ t in (-1 : ℝ)..1, phiThree x t) +
        3 * (∫ t in (-1 : ℝ)..1, t * phiThree x t) := by
    have hphi_int : IntervalIntegrable (phiThree x) volume (-1 : ℝ) 1 :=
      (continuousOn_phiThree hx).intervalIntegrable_of_Icc (by norm_num)
    have htphi_int : IntervalIntegrable (fun t ↦ t * phiThree x t) volume (-1 : ℝ) 1 :=
      (continuousOn_id.mul (continuousOn_phiThree hx)).intervalIntegrable_of_Icc (by norm_num)
    have hrew2 : (fun t : ℝ ↦ (-x 2 + 3 * t) * phiThree x t) =
        fun t ↦ (-x 2 * phiThree x t) + (3 * (t * phiThree x t)) := by
      ext t; ring
    rw [hrew2, intervalIntegral.integral_add (hphi_int.const_mul _) (htphi_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit, show ∫ t in (-1 : ℝ)..1, phiThree x t = 2 by linarith] at hgrad0
  refine ⟨hmass, ?_⟩
  linarith

private noncomputable def gThree (r₂ x₂ b t : ℝ) : ℝ :=
  (1 + r₂ - 2 * x₂ * t - 2 * b * Real.sqrt (1 - t ^ 2)) ^ (-(1 / 2 : ℝ)) +
    (1 + r₂ - 2 * x₂ * t + 2 * b * Real.sqrt (1 - t ^ 2)) ^ (-(1 / 2 : ℝ))

private lemma phiThree_eq_half_integral_antipodal {x : E₃} (hx : x ∈ ball 0 1)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    phiThree x t =
      (1 / 2) *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          gThree (‖x‖ ^ 2) (x 2)
            |⟪MeasureTheory.euclideanDropLast 2 x, (ζ : EuclideanSpace ℝ (Fin 2))⟫| t
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let S₁ := sphere (0 : E₂) 1
  let μ₂ := TauCeti.Probability.uniformSphereMeasure E₂
  let v := MeasureTheory.euclideanDropLast 2 x
  let h : S₁ → ℝ := fun ζ ↦
    (1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫) ^ (-(1 / 2 : ℝ))
  let negL : E₂ ≃ₗᵢ[ℝ] E₂ := LinearIsometryEquiv.neg ℝ
  let negS : S₁ → S₁ := Subtype.map negL fun u hu ↦ by
    change -u ∈ sphere (0 : E₂) 1
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp hu
  have hmap : Measure.map negS μ₂ = μ₂ := negL.map_uniformSphereMeasure
  have hmeas_negS : Measurable negS := Measurable.subtype_mk (by fun_prop)
  have hh_meas : AEStronglyMeasurable h μ₂ :=
    (by fun_prop : Measurable h).aestronglyMeasurable
  have hh_meas_map : AEStronglyMeasurable h (Measure.map negS μ₂) := by
    rwa [hmap]
  have hint_neg : ∫ ζ : S₁, h (negS ζ) ∂μ₂ = ∫ ζ : S₁, h ζ ∂μ₂ := by
    rw [← MeasureTheory.integral_map hmeas_negS.aemeasurable hh_meas_map, hmap]
  have hsum : (fun ζ : S₁ ↦ h ζ + h (negS ζ)) =
      fun ζ : S₁ ↦ gThree (‖x‖ ^ 2) (x 2) |⟪v, (ζ : E₂)⟫| t := by
    ext ζ
    have hneg_in : ⟪v, (negS ζ : E₂)⟫ = -⟪v, (ζ : E₂)⟫ := by
      change ⟪v, -(ζ : E₂)⟫ = -⟪v, (ζ : E₂)⟫
      exact inner_neg_right v (ζ : E₂)
    dsimp only [h, gThree]
    rw [hneg_in]
    rcases le_total 0 ⟪v, (ζ : E₂)⟫ with h0 | h0
    · rw [abs_of_nonneg h0]; ring
    · rw [abs_of_nonpos h0]; ring
  have hint1 : Integrable h μ₂ := by
    have hcont : Continuous h := by
      refine Continuous.rpow_const (by fun_prop) fun ζ ↦ Or.inl ?_
      have hpos : 0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * Real.sqrt (1 - t ^ 2) * ⟪v, (ζ : E₂)⟫ := by
        linarith [phiThree_base_ge_one_sub_norm_sq x ht ζ, sq_pos_of_pos (sub_pos.mpr hx1)]
      exact hpos.ne'
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable B (ae_of_all _ fun ζ ↦ hB ζ (mem_univ _))
  have hint2 : Integrable (fun ζ : S₁ ↦ h (negS ζ)) μ₂ := by
    change Integrable (h ∘ negS) μ₂
    exact (integrable_map_measure hh_meas_map hmeas_negS.aemeasurable).mp (by rwa [hmap])
  have h2 : phiThree x t + phiThree x t =
      ∫ ζ : S₁, gThree (‖x‖ ^ 2) (x 2) |⟪v, (ζ : E₂)⟫| t ∂μ₂ := by
    rw [phiThree_def]
    change (∫ ζ : S₁, h ζ ∂μ₂) + (∫ ζ : S₁, h ζ ∂μ₂) = _
    conv_lhs => rhs; rw [← hint_neg]
    rw [← integral_add hint1 hint2, hsum]
  linarith

private lemma monotoneOn_gThree {r₂ x₂ b : ℝ} (hb : 0 ≤ b) (hx₂ : 0 ≤ x₂)
    (hbx : b ^ 2 + x₂ ^ 2 ≤ r₂) (hr₂ : r₂ < 1) :
    MonotoneOn (gThree r₂ x₂ b) (Icc (-1 : ℝ) x₂) := by
  have hx₂1 : x₂ < 1 := by nlinarith [sq_nonneg b]
  let A : ℝ → ℝ := fun t ↦ 1 + r₂ - 2 * x₂ * t - 2 * b * Real.sqrt (1 - t ^ 2)
  let B : ℝ → ℝ := fun t ↦ 1 + r₂ - 2 * x₂ * t + 2 * b * Real.sqrt (1 - t ^ 2)
  have hAB_pos : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → 0 < A t ∧ 0 < B t := fun {t} ht ↦ by
    have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t
    have hcs1 : (x₂ * t + b * Real.sqrt (1 - t ^ 2)) ^ 2 ≤ r₂ := by
      have h0 : 0 ≤ (x₂ * Real.sqrt (1 - t ^ 2) - b * t) ^ 2 := sq_nonneg _
      nlinarith
    have hcs2 : (x₂ * t - b * Real.sqrt (1 - t ^ 2)) ^ 2 ≤ r₂ := by
      have h0 : 0 ≤ (x₂ * Real.sqrt (1 - t ^ 2) + b * t) ^ 2 := sq_nonneg _
      nlinarith
    have hr2_nn : 0 ≤ r₂ := by nlinarith [sq_nonneg b, sq_nonneg x₂]
    dsimp only [A, B]
    refine ⟨?_, ?_⟩ <;> nlinarith
  have hcont : ContinuousOn (gThree r₂ x₂ b) (Icc (-1 : ℝ) x₂) := by
    refine ContinuousOn.add ?_ ?_ <;>
      refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    · exact (hAB_pos ⟨ht.1, ht.2.trans hx₂1.le⟩).1.ne'
    · exact (hAB_pos ⟨ht.1, ht.2.trans hx₂1.le⟩).2.ne'
  refine monotoneOn_of_deriv_nonneg (convex_Icc (-1 : ℝ) x₂) hcont ?_ ?_
  · rw [interior_Icc]
    intro t ht
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hx₂1.le⟩
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx₂1]
    have hsq_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
        ((0 - 2 * t ^ 1) / (2 * Real.sqrt (1 - t ^ 2))) t := by
      convert (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt h1t.ne' using 1
      norm_num
    have hAd := (((hasDerivAt_id' t).const_mul (2 * x₂)).const_sub (1 + r₂)).sub
      (hsq_d.const_mul (2 * b))
    have hBd := (((hasDerivAt_id' t).const_mul (2 * x₂)).const_sub (1 + r₂)).add
      (hsq_d.const_mul (2 * b))
    exact ((hAd.rpow_const (Or.inl (hAB_pos ht1).1.ne')).add
      (hBd.rpow_const (Or.inl (hAB_pos ht1).2.ne'))).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have ht1 : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hx₂1.le⟩
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hx₂1]
    have hs_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
    have hsq_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
        ((0 - 2 * t ^ 1) / (2 * Real.sqrt (1 - t ^ 2))) t := by
      convert (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt h1t.ne' using 1
      norm_num
    have hAd := (((hasDerivAt_id' t).const_mul (2 * x₂)).const_sub (1 + r₂)).sub
      (hsq_d.const_mul (2 * b))
    have hBd := (((hasDerivAt_id' t).const_mul (2 * x₂)).const_sub (1 + r₂)).add
      (hsq_d.const_mul (2 * b))
    have hgd := (hAd.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hAB_pos ht1).1.ne')).add
      (hBd.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hAB_pos ht1).2.ne'))
    change 0 ≤ deriv
      ((fun y ↦ ((fun x ↦ 1 + r₂ - 2 * x₂ * x) - fun y ↦ 2 * b * √(1 - y ^ 2)) y ^ (-(1 / 2 : ℝ))) +
        fun y ↦ ((fun x ↦ 1 + r₂ - 2 * x₂ * x) + fun y ↦ 2 * b * √(1 - y ^ 2)) y ^ (-(1 / 2 : ℝ))) t
    rw [hgd.deriv]
    have hpow : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hpow]
    have hrew :
        (-(2 * x₂ * 1) - 2 * b * ((0 - 2 * t ^ 1) / (2 * Real.sqrt (1 - t ^ 2)))) * -(1 / 2 : ℝ) *
          ((fun x ↦ 1 + r₂ - 2 * x₂ * x) - fun y ↦ 2 * b * Real.sqrt (1 - y ^ 2)) t ^
            (-(3 / 2 : ℝ)) +
        (-(2 * x₂ * 1) + 2 * b * ((0 - 2 * t ^ 1) / (2 * Real.sqrt (1 - t ^ 2)))) * -(1 / 2 : ℝ) *
          ((fun x ↦ 1 + r₂ - 2 * x₂ * x) + fun y ↦ 2 * b * Real.sqrt (1 - y ^ 2)) t ^
            (-(3 / 2 : ℝ)) =
        (x₂ - b * t / Real.sqrt (1 - t ^ 2)) * (A t) ^ (-(3 / 2 : ℝ)) +
          (x₂ + b * t / Real.sqrt (1 - t ^ 2)) * (B t) ^ (-(3 / 2 : ℝ)) := by
      dsimp only [A, B]
      simp only [Pi.sub_apply, Pi.add_apply]
      field_simp [hs_pos.ne']
      ring
    rw [hrew]
    rcases le_total t 0 with ht0 | ht0
    · have hA_le_B : A t ≤ B t := by dsimp only [A, B]; nlinarith
      have hpow_le : (B t) ^ (-(3 / 2 : ℝ)) ≤ (A t) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (hAB_pos ht1).1 hA_le_B (by norm_num)
      have hbt_nn : 0 ≤ -b * t / Real.sqrt (1 - t ^ 2) :=
        div_nonneg (by nlinarith) hs_pos.le
      have hsum_nn : 0 ≤ (A t) ^ (-(3 / 2 : ℝ)) + (B t) ^ (-(3 / 2 : ℝ)) :=
        add_nonneg (Real.rpow_nonneg (hAB_pos ht1).1.le _) (Real.rpow_nonneg (hAB_pos ht1).2.le _)
      have hdiff_nn : 0 ≤ (A t) ^ (-(3 / 2 : ℝ)) - (B t) ^ (-(3 / 2 : ℝ)) := sub_nonneg.mpr hpow_le
      have hid :
          (x₂ - b * t / Real.sqrt (1 - t ^ 2)) * (A t) ^ (-(3 / 2 : ℝ)) +
            (x₂ + b * t / Real.sqrt (1 - t ^ 2)) * (B t) ^ (-(3 / 2 : ℝ)) =
          x₂ * ((A t) ^ (-(3 / 2 : ℝ)) + (B t) ^ (-(3 / 2 : ℝ))) +
            (-b * t / Real.sqrt (1 - t ^ 2)) *
              ((A t) ^ (-(3 / 2 : ℝ)) - (B t) ^ (-(3 / 2 : ℝ))) := by ring
      rw [hid]
      nlinarith
    · have hb_le_s : b ≤ Real.sqrt (1 - t ^ 2) := by
        have hsq : b ^ 2 ≤ Real.sqrt (1 - t ^ 2) ^ 2 := by
          rw [Real.sq_sqrt h1t.le]; nlinarith [ht.2]
        nlinarith [hs_pos]
      have hbt_le : b * t / Real.sqrt (1 - t ^ 2) ≤ x₂ := by
        rw [div_le_iff₀ hs_pos]
        nlinarith [ht.2]
      have hc1 : 0 ≤ x₂ - b * t / Real.sqrt (1 - t ^ 2) := sub_nonneg.mpr hbt_le
      have hc2 : 0 ≤ x₂ + b * t / Real.sqrt (1 - t ^ 2) := by
        linarith [div_nonneg (mul_nonneg hb ht0) hs_pos.le]
      exact add_nonneg (mul_nonneg hc1 (Real.rpow_nonneg (hAB_pos ht1).1.le _))
        (mul_nonneg hc2 (Real.rpow_nonneg (hAB_pos ht1).2.le _))

/-- Monotonicity of `phiThree x` on `[-1, x 2]` when `x ∈ ball 0 1` and `0 ≤ x 2`. -/
theorem monotoneOn_phiThree_left {x : E₃} (hx : x ∈ ball 0 1) (hx2 : 0 ≤ x 2) :
    MonotoneOn (phiThree x) (Icc (-1 : ℝ) (x 2)) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hx2_le1 : x 2 ≤ 1 := by
    have h1 : |x 2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
    linarith [abs_le.mp h1]
  have ht₁' : t₁ ∈ Icc (-1 : ℝ) 1 := ⟨ht₁.1, ht₁.2.trans hx2_le1⟩
  have ht₂' : t₂ ∈ Icc (-1 : ℝ) 1 := ⟨ht₂.1, ht₂.2.trans hx2_le1⟩
  rw [phiThree_eq_half_integral_antipodal hx ht₁', phiThree_eq_half_integral_antipodal hx ht₂']
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let S₁ := sphere (0 : E₂) 1
  let μ₂ := TauCeti.Probability.uniformSphereMeasure E₂
  let v := MeasureTheory.euclideanDropLast 2 x
  have hint_g : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun ζ : S₁ ↦ gThree (‖x‖ ^ 2) (x 2) |⟪v, (ζ : E₂)⟫| t) μ₂ := fun t ht ↦ by
    have hA_pos : ∀ ζ : S₁,
        0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t - 2 * |⟪v, (ζ : E₂)⟫| * Real.sqrt (1 - t ^ 2) := fun ζ ↦ by
      rcases le_total 0 ⟪v, (ζ : E₂)⟫ with h0 | h0
      · rw [abs_of_nonneg h0]
        linarith [phiThree_base_ge_one_sub_norm_sq x ht ζ,
          sq_pos_of_pos (sub_pos.mpr hx1)]
      · rw [abs_of_nonpos h0]
        let negζ : S₁ := ⟨-(ζ : E₂), by
          rw [mem_sphere_zero_iff_norm, norm_neg]; exact norm_eq_of_mem_sphere ζ⟩
        have h1 := phiThree_base_ge_one_sub_norm_sq x ht negζ
        have h2 : ⟪v, (negζ : E₂)⟫ = -⟪v, (ζ : E₂)⟫ := inner_neg_right v (ζ : E₂)
        rw [h2] at h1
        linarith [sq_pos_of_pos (sub_pos.mpr hx1)]
    have hB_pos : ∀ ζ : S₁,
        0 < 1 + ‖x‖ ^ 2 - 2 * x 2 * t + 2 * |⟪v, (ζ : E₂)⟫| * Real.sqrt (1 - t ^ 2) := fun ζ ↦ by
      nlinarith [hA_pos ζ, abs_nonneg ⟪v, (ζ : E₂)⟫, Real.sqrt_nonneg (1 - t ^ 2)]
    have hcont : Continuous fun ζ : S₁ ↦ gThree (‖x‖ ^ 2) (x 2) |⟪v, (ζ : E₂)⟫| t :=
      (Continuous.rpow_const (by fun_prop) fun ζ ↦ Or.inl (hA_pos ζ).ne').add
        (Continuous.rpow_const (by fun_prop) fun ζ ↦ Or.inl (hB_pos ζ).ne')
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable B (ae_of_all _ fun ζ ↦ hB ζ (mem_univ _))
  refine integral_mono (hint_g t₁ ht₁') (hint_g t₂ ht₂') fun ζ ↦ ?_
  have hb_sq : |⟪v, (ζ : E₂)⟫| ^ 2 + x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs]
    have hcs : |⟪v, (ζ : E₂)⟫| ≤ ‖v‖ := by
      simpa only [norm_eq_of_mem_sphere ζ, mul_one] using abs_real_inner_le_norm v (ζ : E₂)
    have hcs2 : ⟪v, (ζ : E₂)⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hnorm := norm_sq_euclideanDropLast_two_add_sq x
    dsimp only [v] at hcs2 hnorm ⊢
    linarith
  exact monotoneOn_gThree (abs_nonneg _) hx2 hb_sq (by nlinarith [norm_nonneg x]) ht₁ ht₂ ht₁₂

end ThreeDimSliceKernel

end Papers.arxiv_2111_02618
