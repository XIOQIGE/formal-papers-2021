module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Kraus, Annika Moucha, and Oliver Roth,
   "A sharp Bernstein-type inequality and application to the Carleson embedding theorem with matrix
   weights", arXiv:2110.10730 (v1), https://arxiv.org/abs/2110.10730v1. Original paper copyright (c)
   2021 Daniela Kraus, Annika Moucha, and Oliver Roth, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0, see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
   or copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Complex Matrix Bellman Supermartingale, Adjugate Node Polynomials, and Cube Resolvent Limits

This module develops the complex-matrix Bellman quadratic-over-linear supermartingale inequality,
Cramer–adjugate node polynomials, and measure-theoretic cube resolvent estimates underlying the
Culiuc–Treil proof of the weighted martingale Carleson embedding theorem with matrix weights and
its sharp constant $4 d^2$ obtained by Kraus, Moucha, and Roth.

1. **Bellman quadratic-over-linear convexity and supermartingale step** (`namespace Matrix`):
   positive definiteness of convex combinations of positive-definite matrices, joint convexity of
   $(F, Y) \mapsto \mathrm{Re}\,\langle F, Y^{-1} F \rangle$, the matrix-inverse second-order defect
   bound, and the combined Bellman supermartingale step for $Y = W_\varepsilon + t M$.
2. **Adjugate matrix node polynomial** (`Matrix.bellmanNodePoly`): construction via Cramer's rule
   on $(I + t \widetilde{M})$, degree bound $2(d - 1)$ via vanishing coefficients above
   $2(d - 1)$, real nonnegativity on $\mathbb{R}$, exact value at $0$, and upper growth bound
   $(1 + t)^{2d} \|A_0^{1/2} W_0 (W_\varepsilon + t M_0)^{-1} F_0\|^2$ for $t \ge 0$ when
   $0 \le M_0 \le W_\varepsilon$.
3. **Measure-theoretic cube integrals and resolvent limits** (`namespace MeasureTheory`):
   measurability of $x \mapsto W(x)^{1/2}$, set integrability of $W(x)^{1/2} g(x)$ and $W(x) f(x)$,
   the regularized leaf Cauchy–Schwarz inequality, $\varepsilon \to 0^+$ range convergence on cube
   averages, and $\delta \to 0^+$ resolvent approximation in $L^2(\tau)$ and on cube integrals.

## Main declarations

- Bellman quadratic-over-linear defect: `Matrix.PosDef.sum_smul_of_sum_eq_one`,
  `Matrix.re_inner_inv_sum_smul_le`, `Matrix.re_inner_inv_mul_sub_mul_inv_le`,
  `Matrix.bellman_supermartingale_step_le`.
- Adjugate node polynomial: `Matrix.bellmanNodePoly`, `Matrix.bellmanNodePoly_def`,
  `Matrix.bellmanNodePoly_zero_right`, `Matrix.coeff_bellmanNodePoly_eq_zero_of_gt`,
  `Matrix.eval_bellmanNodePoly_nonneg`, `Matrix.eval_zero_bellmanNodePoly`,
  `Matrix.norm_eval_bellmanNodePoly_le`.
- Cube integrals and resolvent limits: `MeasureTheory.measurable_cfcSqrt_matrix`,
  `MeasureTheory.posSemidef_setIntegral_matrix_complex`,
  `MeasureTheory.integrableOn_cfcSqrt_toEuclideanLin`,
  `MeasureTheory.integrableOn_toEuclideanLin_of_integrable_norm_cfcSqrt_sq`,
  `MeasureTheory.mul_re_inner_inv_add_smul_le_setIntegral_norm_sq`,
  `MeasureTheory.tendsto_mul_inv_add_smul_cubeAvg`,
  `MeasureTheory.aestronglyMeasurable_weightedResolvent`,
  `MeasureTheory.integrable_norm_cfcSqrt_weightedResolvent_sq`,
  `MeasureTheory.tendsto_weighted_resolvent_approx`.
- Concrete `Fin 2` non-vacuity check: `Matrix.bellmanNodePoly_fin_two_sanity`.

## Source correspondence

- `arXiv:2110.10730v1`, `\label{satz:a}` (Carleson embedding theorem for matrix weights and sharp
  constant $C(d) = 4 d^2$) and Section 3 Remark (`p_I` node polynomials of degree $\le 2(d - 1)$):
  all declarations above provide the matrix Bellman supermartingale, adjugate node polynomial, and
  measure-theoretic limit steps required to deduce the matrix Carleson embedding equivalences.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_10730

open Matrix MeasureTheory Polynomial Set
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial
  Topology

/-! ### Section 1: Bellman Quadratic-Over-Linear Supermartingale Defect -/

namespace Matrix

section BellmanDefect

private lemma toEuclideanLin_mul_apply {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ)
    (x : EuclideanSpace ℂ (Fin d)) :
    P.toEuclideanLin (Q.toEuclideanLin x) = (P * Q).toEuclideanLin x := by
  simp only [toEuclideanLin, toLpLin_apply, mulVec_mulVec]

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin x = x := by
  ext i; simp

private lemma re_inner_posSemidef_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (u : EuclideanSpace ℂ (Fin d)) :
    0 ≤ (⟪u, M.toEuclideanLin u⟫_ℂ).re := by
  have heq : ⟪u, M.toEuclideanLin u⟫_ℂ = star u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
      Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h := hM.re_dotProduct_nonneg u.ofLp
  rwa [RCLike.re_eq_complex_re, ← heq] at h

private lemma re_inner_comm_complex {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by
  rw [← inner_conj_symm, Complex.conj_re]

private lemma euclidean_real_smul_eq {d : ℕ} (r : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    r • v = (r : ℂ) • v := by
  ext i; simp [Complex.real_smul]

private lemma inner_hermitian_toEuclideanLin {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪M.toEuclideanLin x, y⟫_ℂ = ⟪x, M.toEuclideanLin y⟫_ℂ := by
  conv_lhs => rw [← hM.eq, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma posSemidef_coe_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) : ((c : ℂ) • M).PosSemidef :=
  hM.smul (RCLike.ofReal_nonneg.mpr hc)

private lemma posDef_coe_smul {d : ℕ} {c : ℝ} (hc : 0 < c) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosDef) : ((c : ℂ) • M).PosDef :=
  hM.smul (RCLike.ofReal_pos.mpr hc)

/-- A convex combination of positive-definite complex matrices with nonnegative weights summing to
`1` is positive definite. -/
theorem PosDef.sum_smul_of_sum_eq_one {d : ℕ} {κ : Type*} {s : Finset κ} {θ : κ → ℝ}
    (hθ_nn : ∀ k ∈ s, 0 ≤ θ k) (hθ_sum : ∑ k ∈ s, θ k = 1)
    {Y : κ → Matrix (Fin d) (Fin d) ℂ} (hY : ∀ k ∈ s, (Y k).PosDef) :
    (∑ k ∈ s, (θ k : ℂ) • Y k).PosDef := by
  classical
  have hex : ∃ k₀ ∈ s, 0 < θ k₀ := by
    by_contra! hall
    have hle : ∑ k ∈ s, θ k ≤ 0 := Finset.sum_nonpos hall
    linarith
  obtain ⟨k₀, hk₀, hθ₀⟩ := hex
  rw [← Finset.add_sum_erase s (fun k ↦ (θ k : ℂ) • Y k) hk₀]
  refine (posDef_coe_smul hθ₀ (hY k₀ hk₀)).add_posSemidef ?_
  exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
    fun k hk ↦ posSemidef_coe_smul (hθ_nn k (Finset.mem_of_mem_erase hk))
      (hY k (Finset.mem_of_mem_erase hk)).posSemidef

/-- Joint convexity of `(F, Y) ↦ Re ⟪F, Y⁻¹ F⟫` over a finite convex combination of vectors `F k`
and positive-definite complex matrices `Y k`. -/
theorem re_inner_inv_sum_smul_le {d : ℕ} {κ : Type*} {s : Finset κ} {θ : κ → ℝ}
    (hθ_nn : ∀ k ∈ s, 0 ≤ θ k) (hθ_sum : ∑ k ∈ s, θ k = 1)
    (F : κ → EuclideanSpace ℂ (Fin d)) {Y : κ → Matrix (Fin d) (Fin d) ℂ}
    (hY : ∀ k ∈ s, (Y k).PosDef) :
    (⟪∑ k ∈ s, θ k • F k,
        (∑ k ∈ s, (θ k : ℂ) • Y k)⁻¹.toEuclideanLin (∑ k ∈ s, θ k • F k)⟫_ℂ).re ≤
      ∑ k ∈ s, θ k * (⟪F k, (Y k)⁻¹.toEuclideanLin (F k)⟫_ℂ).re := by
  set Ybar := ∑ k ∈ s, (θ k : ℂ) • Y k
  set Fbar := ∑ k ∈ s, θ k • F k
  have hYbar : Ybar.PosDef := PosDef.sum_smul_of_sum_eq_one hθ_nn hθ_sum hY
  set u : EuclideanSpace ℂ (Fin d) := Ybar⁻¹.toEuclideanLin Fbar
  have hYbar_u : Ybar.toEuclideanLin u = Fbar := by
    rw [toEuclideanLin_mul_apply, mul_nonsing_inv Ybar ((isUnit_iff_isUnit_det _).mp hYbar.isUnit),
      toEuclideanLin_one_apply]
  have hterm : ∀ k ∈ s, 0 ≤ θ k * (⟪F k, (Y k)⁻¹.toEuclideanLin (F k)⟫_ℂ).re -
      2 * (θ k * (⟪F k, u⟫_ℂ).re) + θ k * (⟪u, (Y k).toEuclideanLin u⟫_ℂ).re := by
    intro k hk
    set vk := (Y k)⁻¹.toEuclideanLin (F k)
    have hYkv : (Y k).toEuclideanLin vk = F k := by
      rw [toEuclideanLin_mul_apply,
        mul_nonsing_inv (Y k) ((isUnit_iff_isUnit_det _).mp (hY k hk).isUnit),
        toEuclideanLin_one_apply]
    have hq := re_inner_posSemidef_nonneg (hY k hk).posSemidef (vk - u)
    have hexp : (⟪vk - u, (Y k).toEuclideanLin (vk - u)⟫_ℂ).re =
        (⟪F k, vk⟫_ℂ).re - 2 * (⟪F k, u⟫_ℂ).re + (⟪u, (Y k).toEuclideanLin u⟫_ℂ).re := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        Complex.sub_re, Complex.sub_re, Complex.sub_re,
        ← inner_hermitian_toEuclideanLin (hY k hk).isHermitian vk u, hYkv,
        re_inner_comm_complex vk (F k), re_inner_comm_complex u (F k)]
      ring
    rw [hexp] at hq
    have hm := mul_nonneg (hθ_nn k hk) hq
    linarith
  have hsum_nn : 0 ≤ ∑ k ∈ s, (θ k * (⟪F k, (Y k)⁻¹.toEuclideanLin (F k)⟫_ℂ).re -
      2 * (θ k * (⟪F k, u⟫_ℂ).re) + θ k * (⟪u, (Y k).toEuclideanLin u⟫_ℂ).re) :=
    Finset.sum_nonneg hterm
  have hsum_F : ∑ k ∈ s, θ k * (⟪F k, u⟫_ℂ).re = (⟪Fbar, u⟫_ℂ).re := by
    simp only [Fbar, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [euclidean_real_smul_eq, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsum_Y : ∑ k ∈ s, θ k * (⟪u, (Y k).toEuclideanLin u⟫_ℂ).re = (⟪Fbar, u⟫_ℂ).re := by
    have hlin : Ybar.toEuclideanLin u = ∑ k ∈ s, (θ k : ℂ) • (Y k).toEuclideanLin u := by
      simp only [Ybar, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    calc ∑ k ∈ s, θ k * (⟪u, (Y k).toEuclideanLin u⟫_ℂ).re
        = (⟪u, ∑ k ∈ s, (θ k : ℂ) • (Y k).toEuclideanLin u⟫_ℂ).re := by
            simp only [inner_sum, inner_smul_right, Complex.re_sum, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ = (⟪u, Fbar⟫_ℂ).re := by rw [← hlin, hYbar_u]
      _ = (⟪Fbar, u⟫_ℂ).re := re_inner_comm_complex u Fbar
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_F, hsum_Y] at hsum_nn
  linarith

/-- Matrix-inverse second-order defect inequality: for positive-definite `Y` and `Ybar` with
Hermitian difference `Y - Ybar`,
`Re ⟪F₀, Y⁻¹ (Y - Ybar) Y⁻¹ F₀⟫ ≤ Re ⟪F₀, Ybar⁻¹ F₀⟫ - Re ⟪F₀, Y⁻¹ F₀⟫`. -/
theorem re_inner_inv_mul_sub_mul_inv_le {d : ℕ} {Y Ybar : Matrix (Fin d) (Fin d) ℂ}
    (hY : Y.PosDef) (hYbar : Ybar.PosDef) (hD_herm : (Y - Ybar).IsHermitian)
    (F₀ : EuclideanSpace ℂ (Fin d)) :
    (⟪F₀, (Y⁻¹ * (Y - Ybar) * Y⁻¹).toEuclideanLin F₀⟫_ℂ).re ≤
      (⟪F₀, Ybar⁻¹.toEuclideanLin F₀⟫_ℂ).re - (⟪F₀, Y⁻¹.toEuclideanLin F₀⟫_ℂ).re := by
  have hYu : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hYbaru : IsUnit Ybar.det := (isUnit_iff_isUnit_det Ybar).mp hYbar.isUnit
  set D := Y - Ybar
  have hid : (Ybar⁻¹ - Y⁻¹) - Y⁻¹ * D * Y⁻¹ = (D * Y⁻¹)ᴴ * Ybar⁻¹ * (D * Y⁻¹) := by
    rw [conjTranspose_mul, hY.inv.isHermitian.eq, hD_herm.eq]
    have h1 : Y⁻¹ * D * Ybar⁻¹ = Ybar⁻¹ - Y⁻¹ := by
      calc Y⁻¹ * (Y - Ybar) * Ybar⁻¹
          = (Y⁻¹ * Y - Y⁻¹ * Ybar) * Ybar⁻¹ := by rw [Matrix.mul_sub]
        _ = (1 - Y⁻¹ * Ybar) * Ybar⁻¹ := by rw [nonsing_inv_mul Y hYu]
        _ = Ybar⁻¹ - Y⁻¹ * (Ybar * Ybar⁻¹) := by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = Ybar⁻¹ - Y⁻¹ := by rw [mul_nonsing_inv Ybar hYbaru, Matrix.mul_one]
    have h2 : D * Y⁻¹ = 1 - Ybar * Y⁻¹ := by
      rw [Matrix.sub_mul, mul_nonsing_inv Y hYu]
    calc (Ybar⁻¹ - Y⁻¹) - Y⁻¹ * D * Y⁻¹
        = (Ybar⁻¹ - Y⁻¹) - (Y⁻¹ * Y * Y⁻¹ - Y⁻¹ * Ybar * Y⁻¹) := by
            simp only [D, Matrix.mul_sub, Matrix.sub_mul]
      _ = (Ybar⁻¹ - Y⁻¹) - (Y⁻¹ - Y⁻¹ * Ybar * Y⁻¹) := by
            rw [nonsing_inv_mul Y hYu, Matrix.one_mul]
      _ = (Ybar⁻¹ - Y⁻¹) * (1 - Ybar * Y⁻¹) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← Matrix.mul_assoc Ybar⁻¹ Ybar Y⁻¹,
              nonsing_inv_mul Ybar hYbaru, Matrix.one_mul, ← Matrix.mul_assoc Y⁻¹ Ybar Y⁻¹]
      _ = (Y⁻¹ * D * Ybar⁻¹) * (D * Y⁻¹) := by rw [h1, h2]
      _ = Y⁻¹ * D * Ybar⁻¹ * (D * Y⁻¹) := rfl
  have hpsd : ((Ybar⁻¹ - Y⁻¹) - Y⁻¹ * D * Y⁻¹).PosSemidef := by
    rw [hid]
    exact hYbar.inv.posSemidef.conjTranspose_mul_mul_same (D * Y⁻¹)
  have hnn := re_inner_posSemidef_nonneg hpsd F₀
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_right,
    inner_sub_right, Complex.sub_re, Complex.sub_re] at hnn
  linarith

/-- One-step Bellman supermartingale inequality for `Y = Wε + t • M`: combining convexity of
`(F, Y) ↦ Re ⟪F, Y⁻¹ F⟫` over children `k ∈ s` with the inverse defect identity isolates the
Carleson quadratic term `t * ‖A₀^{1/2} W₀ Y₀⁻¹ F₀‖ ^ 2`. -/
theorem bellman_supermartingale_step_le {d : ℕ} {κ : Type*} {s : Finset κ} {θ : κ → ℝ}
    (hθ_nn : ∀ k ∈ s, 0 ≤ θ k) (hθ_sum : ∑ k ∈ s, θ k = 1)
    {W₀ A₀ Wε M₀ : Matrix (Fin d) (Fin d) ℂ} (hW₀ : W₀.PosSemidef) (hA₀ : A₀.PosSemidef)
    (hWε : Wε.PosDef) {Wε_child : κ → Matrix (Fin d) (Fin d) ℂ}
    (hWε_child : ∀ k ∈ s, (Wε_child k).PosDef)
    (hWε_avg : ∑ k ∈ s, (θ k : ℂ) • Wε_child k = Wε)
    (hM₀ : M₀.PosSemidef) {M_child : κ → Matrix (Fin d) (Fin d) ℂ}
    (hM_child : ∀ k ∈ s, (M_child k).PosSemidef)
    (hM_step : M₀ - ∑ k ∈ s, (θ k : ℂ) • M_child k = W₀ * A₀ * W₀)
    {F₀ : EuclideanSpace ℂ (Fin d)} {F_child : κ → EuclideanSpace ℂ (Fin d)}
    (hF₀ : F₀ = ∑ k ∈ s, θ k • F_child k) {t : ℝ} (ht : 0 ≤ t) :
    t * ‖(CFC.sqrt A₀).toEuclideanLin
          (W₀.toEuclideanLin ((Wε + (t : ℂ) • M₀)⁻¹.toEuclideanLin F₀))‖ ^ 2 ≤
      (∑ k ∈ s,
        θ k * (⟪F_child k, (Wε_child k + (t : ℂ) • M_child k)⁻¹.toEuclideanLin (F_child k)⟫_ℂ).re) -
        (⟪F₀, (Wε + (t : ℂ) • M₀)⁻¹.toEuclideanLin F₀⟫_ℂ).re := by
  set Y₀ := Wε + (t : ℂ) • M₀
  set Yk : κ → Matrix (Fin d) (Fin d) ℂ := fun k ↦ Wε_child k + (t : ℂ) • M_child k
  set Ybar := ∑ k ∈ s, (θ k : ℂ) • Yk k
  have hY₀ : Y₀.PosDef := hWε.add_posSemidef (posSemidef_coe_smul ht hM₀)
  have hYk : ∀ k ∈ s, (Yk k).PosDef := fun k hk ↦
    (hWε_child k hk).add_posSemidef (posSemidef_coe_smul ht (hM_child k hk))
  have hYbar : Ybar.PosDef := PosDef.sum_smul_of_sum_eq_one hθ_nn hθ_sum hYk
  have hconv := re_inner_inv_sum_smul_le hθ_nn hθ_sum F_child hYk
  rw [← hF₀] at hconv
  have hdef := re_inner_inv_mul_sub_mul_inv_le hY₀ hYbar (hY₀.isHermitian.sub hYbar.isHermitian) F₀
  have hdiff : Y₀ - Ybar = (t : ℂ) • (W₀ * A₀ * W₀) := by
    have hYbar_eq : Ybar = Wε + (t : ℂ) • ∑ k ∈ s, (θ k : ℂ) • M_child k := by
      simp only [Ybar, Yk, smul_add, Finset.sum_add_distrib, hWε_avg, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, mul_comm, ← smul_smul]
    rw [hYbar_eq, show Y₀ = Wε + (t : ℂ) • M₀ from rfl, add_sub_add_left_eq_sub, ← smul_sub,
      hM_step]
  have hquad : (⟪F₀, (Y₀⁻¹ * (Y₀ - Ybar) * Y₀⁻¹).toEuclideanLin F₀⟫_ℂ).re =
      t * ‖(CFC.sqrt A₀).toEuclideanLin (W₀.toEuclideanLin (Y₀⁻¹.toEuclideanLin F₀))‖ ^ 2 := by
    have hsqrt_herm : (CFC.sqrt A₀).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A₀)).isHermitian
    have hsqrt_sq : CFC.sqrt A₀ * CFC.sqrt A₀ = A₀ := CFC.sqrt_mul_sqrt_self A₀ hA₀.nonneg
    set B := CFC.sqrt A₀ * W₀ * Y₀⁻¹
    have hBB : Bᴴ * B = Y₀⁻¹ * (W₀ * A₀ * W₀) * Y₀⁻¹ := by
      simp only [B, conjTranspose_mul, hY₀.inv.isHermitian.eq, hW₀.isHermitian.eq, hsqrt_herm.eq]
      calc Y₀⁻¹ * (W₀ * CFC.sqrt A₀) * (CFC.sqrt A₀ * W₀ * Y₀⁻¹)
          = Y₀⁻¹ * (W₀ * (CFC.sqrt A₀ * CFC.sqrt A₀) * W₀) * Y₀⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = Y₀⁻¹ * (W₀ * A₀ * W₀) * Y₀⁻¹ := by rw [hsqrt_sq]
    have hlin : B.toEuclideanLin F₀ =
        (CFC.sqrt A₀).toEuclideanLin (W₀.toEuclideanLin (Y₀⁻¹.toEuclideanLin F₀)) := by
      simp only [B, ← toEuclideanLin_mul_apply]
    have hnorm : ⟪F₀, (Bᴴ * B).toEuclideanLin F₀⟫_ℂ = ((‖B.toEuclideanLin F₀‖ ^ 2 : ℝ) : ℂ) := by
      have h1 := B.inner_toEuclideanLin_toEuclideanLin 1 F₀
      rw [Matrix.mul_one, toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K] at h1
      exact_mod_cast h1.symm
    rw [hdiff, Matrix.mul_smul, Matrix.smul_mul, ← hBB, map_smul, LinearMap.smul_apply,
      inner_smul_right, hnorm, ← Complex.ofReal_mul, Complex.ofReal_re, hlin]
  linarith

end BellmanDefect

/-! ### Section 2: Adjugate Matrix Polynomial `bellmanNodePoly` -/

section AdjugatePolynomial

/-- Culiuc–Treil adjugate matrix node polynomial associated with matrices `A₀, W₀, Wε, M₀` and
vector `F₀`: setting `S = Wε^{1/2}` and `Mtilde = S⁻¹ * M₀ * S⁻¹`, it is the sum of Hermitian
squares of the coordinates of `(A₀^{1/2} * W₀ * S⁻¹) * adj(1 + X • Mtilde) * (S⁻¹ F₀)`. -/
noncomputable def bellmanNodePoly {d : ℕ} (A₀ W₀ Wε M₀ : Matrix (Fin d) (Fin d) ℂ)
    (F₀ : EuclideanSpace ℂ (Fin d)) : ℂ[X] :=
  let S := CFC.sqrt Wε
  let Mtilde := S⁻¹ * M₀ * S⁻¹
  let Pmat : Matrix (Fin d) (Fin d) ℂ[X] :=
    (1 + (Polynomial.X : ℂ[X]) • Mtilde.map (fun z ↦ Polynomial.C z)).adjugate
  let vPoly : Fin d → ℂ[X] :=
    ((CFC.sqrt A₀ * W₀ * S⁻¹).map (fun z ↦ Polynomial.C z) * Pmat) *ᵥ
      fun j ↦ Polynomial.C ((S⁻¹ *ᵥ F₀.ofLp) j)
  ∑ i : Fin d, vPoly i * (vPoly i).map (starRingEnd ℂ)

/-- Unfolded definition of `Matrix.bellmanNodePoly`. -/
theorem bellmanNodePoly_def {d : ℕ} (A₀ W₀ Wε M₀ : Matrix (Fin d) (Fin d) ℂ)
    (F₀ : EuclideanSpace ℂ (Fin d)) :
    bellmanNodePoly A₀ W₀ Wε M₀ F₀ =
      let S := CFC.sqrt Wε
      let Mtilde := S⁻¹ * M₀ * S⁻¹
      let Pmat : Matrix (Fin d) (Fin d) ℂ[X] :=
        (1 + (Polynomial.X : ℂ[X]) • Mtilde.map (fun z ↦ Polynomial.C z)).adjugate
      let vPoly : Fin d → ℂ[X] :=
        ((CFC.sqrt A₀ * W₀ * S⁻¹).map (fun z ↦ Polynomial.C z) * Pmat) *ᵥ
          fun j ↦ Polynomial.C ((S⁻¹ *ᵥ F₀.ofLp) j)
      ∑ i : Fin d, vPoly i * (vPoly i).map (starRingEnd ℂ) := rfl

@[simp, grind =]
theorem bellmanNodePoly_zero_right {d : ℕ} (A₀ W₀ Wε M₀ : Matrix (Fin d) (Fin d) ℂ) :
    bellmanNodePoly A₀ W₀ Wε M₀ 0 = 0 := by
  rw [bellmanNodePoly_def]
  dsimp only
  have hw : (fun j : Fin d ↦ Polynomial.C
      (((CFC.sqrt Wε)⁻¹ *ᵥ (0 : EuclideanSpace ℂ (Fin d)).ofLp) j)) = 0 := by
    ext j; simp
  rw [hw]
  simp

private lemma coeff_mul_eq_zero_of_gt {p q : ℂ[X]} (a b : ℕ) {m : ℕ}
    (hp : ∀ k, a < k → p.coeff k = 0) (hq : ∀ k, b < k → q.coeff k = 0) (hm : a + b < m) :
    (p * q).coeff m = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  by_cases h1 : a < x.1
  · rw [hp x.1 h1, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

private lemma coeff_finset_sum_eq_zero_of_gt {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (a : ℕ)
    {m : ℕ} (hf : ∀ i ∈ s, ∀ k, a < k → (f i).coeff k = 0) (hm : a < m) :
    (∑ i ∈ s, f i).coeff m = 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hxt ih =>
    rw [Finset.sum_cons, Polynomial.coeff_add, hf x (Finset.mem_cons_self x t) m hm, zero_add]
    exact ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)

private lemma coeff_finset_prod_eq_zero_of_gt {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, ∀ k, 1 < k → (f i).coeff k = 0) :
    ∀ k, s.card < k → (∏ i ∈ s, f i).coeff k = 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    intro k hk
    simp only [Finset.card_empty] at hk
    simp [Polynomial.coeff_one, show k ≠ 0 by omega]
  | cons a t hat ih =>
    intro k hk
    rw [Finset.card_cons] at hk
    rw [Finset.prod_cons]
    exact coeff_mul_eq_zero_of_gt 1 t.card (hf a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)) (by linarith)

private lemma coeff_det_linear_eq_zero_of_gt {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ[X])
    (hQ : ∀ i j k, 1 < k → (Q i j).coeff k = 0) {m : ℕ} (hm : n < m) :
    Q.det.coeff m = 0 := by
  rw [Matrix.det_apply]
  refine coeff_finset_sum_eq_zero_of_gt Finset.univ _ n (fun σ _ k hk ↦ ?_) hm
  have hprod : (∏ i : Fin n, Q (σ i) i).coeff k = 0 :=
    coeff_finset_prod_eq_zero_of_gt Finset.univ (fun i ↦ Q (σ i) i)
      (fun i _ r hr ↦ hQ (σ i) i r hr) k (by simpa using hk)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;> simp [hsign, hprod]

/-- Every coefficient of `bellmanNodePoly A₀ W₀ Wε M₀ F₀` of index strictly greater than
`2 * (d - 1)` vanishes (so `bellmanNodePoly` has degree at most `2 * (d - 1)`). -/
theorem coeff_bellmanNodePoly_eq_zero_of_gt {d : ℕ} (hd : 0 < d)
    (A₀ W₀ Wε M₀ : Matrix (Fin d) (Fin d) ℂ) (F₀ : EuclideanSpace ℂ (Fin d))
    {m : ℕ} (hm : 2 * (d - 1) < m) :
    (bellmanNodePoly A₀ W₀ Wε M₀ F₀).coeff m = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hm' : 2 * n < m := by omega
  rw [bellmanNodePoly_def]
  set S := CFC.sqrt Wε
  set Mtilde := S⁻¹ * M₀ * S⁻¹
  set L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ[X] :=
    1 + (Polynomial.X : ℂ[X]) • Mtilde.map (fun z ↦ Polynomial.C z)
  have hL : ∀ i j k, 1 < k → (L i j).coeff k = 0 := by
    intro i j k hk
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    have hr : r ≠ 0 := by omega
    simp only [L, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Polynomial.coeff_add, Polynomial.coeff_X_mul]
    have h1 : ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ[X]) i j).coeff (r + 1) = 0 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, Polynomial.coeff_one]
    rw [h1, zero_add, Polynomial.coeff_C_of_ne_zero hr]
  have hPmat : ∀ i j k, n < k → (L.adjugate i j).coeff k = 0 := by
    intro i j k hk
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hsign : ((-1 : ℂ[X]) ^ (j + i : ℕ)) = Polynomial.C ((-1 : ℂ) ^ (j + i : ℕ)) := by
      rw [map_pow, map_neg, map_one]
    rw [hsign]
    exact coeff_mul_eq_zero_of_gt 0 n (fun r hr ↦ Polynomial.coeff_C_of_ne_zero (by omega))
      (fun r hr ↦ coeff_det_linear_eq_zero_of_gt _ (fun _ _ s hs ↦ hL _ _ s hs) hr) (by omega)
  set B := (CFC.sqrt A₀ * W₀ * S⁻¹).map (fun z ↦ Polynomial.C z)
  set w : Fin (n + 1) → ℂ[X] := fun j ↦ Polynomial.C ((S⁻¹ *ᵥ F₀.ofLp) j)
  set vPoly : Fin (n + 1) → ℂ[X] := (B * L.adjugate) *ᵥ w
  have hvPoly : ∀ i k, n < k → (vPoly i).coeff k = 0 := by
    intro i k hk
    simp only [vPoly, mulVec, dotProduct, Matrix.mul_apply]
    refine coeff_finset_sum_eq_zero_of_gt Finset.univ _ n (fun j _ r hr ↦ ?_) hk
    refine coeff_mul_eq_zero_of_gt n 0 ?_
      (fun s hs ↦ Polynomial.coeff_C_of_ne_zero (by omega)) (by omega)
    intro s hs
    refine coeff_finset_sum_eq_zero_of_gt Finset.univ _ n (fun l _ q hq ↦ ?_) hs
    exact coeff_mul_eq_zero_of_gt 0 n (fun t ht ↦ Polynomial.coeff_C_of_ne_zero (by omega))
      (hPmat l j) (by omega)
  change (∑ i : Fin (n + 1), vPoly i * (vPoly i).map (starRingEnd ℂ)).coeff m = 0
  refine coeff_finset_sum_eq_zero_of_gt Finset.univ _ (2 * n) (fun i _ k hk ↦ ?_) hm'
  refine coeff_mul_eq_zero_of_gt n n (hvPoly i) (fun r hr ↦ ?_) (by omega)
  rw [Polynomial.coeff_map, hvPoly i r hr, map_zero]

private lemma eval_bellmanNodePoly_real_eq {d : ℕ}
    (A₀ W₀ Wε M₀ : Matrix (Fin d) (Fin d) ℂ) (F₀ : EuclideanSpace ℂ (Fin d)) (t : ℝ) :
    let S := CFC.sqrt Wε
    let Mtilde := S⁻¹ * M₀ * S⁻¹
    let Q := 1 + (t : ℂ) • Mtilde
    (bellmanNodePoly A₀ W₀ Wε M₀ F₀).eval (t : ℂ) =
      ((‖(CFC.sqrt A₀ * W₀ * S⁻¹ * Q.adjugate * S⁻¹).toEuclideanLin F₀‖ ^ 2 : ℝ) : ℂ) := by
  intro S Mtilde Q
  rw [bellmanNodePoly_def]
  set φ : ℂ[X] →+* ℂ := Polynomial.evalRingHom (t : ℂ)
  set L : Matrix (Fin d) (Fin d) ℂ[X] :=
    1 + (Polynomial.X : ℂ[X]) • Mtilde.map (fun z ↦ Polynomial.C z)
  set B := (CFC.sqrt A₀ * W₀ * S⁻¹).map (fun z ↦ Polynomial.C z)
  set w : Fin d → ℂ[X] := fun j ↦ Polynomial.C ((S⁻¹ *ᵥ F₀.ofLp) j)
  set vPoly : Fin d → ℂ[X] := (B * L.adjugate) *ᵥ w
  have hmapL : φ.mapMatrix L = Q := by
    ext i j
    simp only [φ, L, Q, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hmapB : φ.mapMatrix B = CFC.sqrt A₀ * W₀ * S⁻¹ := by
    ext i j
    simp only [φ, B, RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_C]
  have heval_v : ∀ i : Fin d, (vPoly i).eval (t : ℂ) =
      ((CFC.sqrt A₀ * W₀ * S⁻¹ * Q.adjugate * S⁻¹) *ᵥ F₀.ofLp) i := by
    intro i
    have hmv := φ.map_mulVec (B * L.adjugate) w i
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.map_adjugate, hmapB, hmapL] at hmv
    have hw : φ ∘ w = S⁻¹ *ᵥ F₀.ofLp := by
      ext j; simp only [Function.comp_apply, φ, w, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [hw, mulVec_mulVec] at hmv
    simpa only [φ, Polynomial.coe_evalRingHom, Matrix.mul_assoc] using hmv
  have heval_conj : ∀ p : ℂ[X], (p.map (starRingEnd ℂ)).eval (t : ℂ) =
      starRingEnd ℂ (p.eval (t : ℂ)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.map_add, hp, hq]
    | monomial k a => simp [Polynomial.map_monomial, Complex.conj_ofReal]
  change φ (∑ i : Fin d, vPoly i * (vPoly i).map (starRingEnd ℂ)) = _
  rw [map_sum]
  have hterm : ∀ i : Fin d,
      φ (vPoly i * (vPoly i).map (starRingEnd ℂ)) =
        ((‖((CFC.sqrt A₀ * W₀ * S⁻¹ * Q.adjugate * S⁻¹) *ᵥ F₀.ofLp) i‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    simp only [φ, Polynomial.coe_evalRingHom, Polynomial.eval_mul, heval_conj, heval_v,
      Complex.mul_conj', ← Complex.ofReal_pow]
  simp_rw [hterm, ← Complex.ofReal_sum]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- On the real axis, `bellmanNodePoly` takes real nonnegative values (in `ComplexOrder`). -/
theorem eval_bellmanNodePoly_nonneg {d : ℕ}
    (A₀ W₀ Wε M₀ : Matrix (Fin d) (Fin d) ℂ) (F₀ : EuclideanSpace ℂ (Fin d)) (t : ℝ) :
    0 ≤ (bellmanNodePoly A₀ W₀ Wε M₀ F₀).eval (t : ℂ) := by
  rw [eval_bellmanNodePoly_real_eq]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

/-- At `0`, `bellmanNodePoly A₀ W₀ Wε M₀ F₀` evaluates to `‖A₀^{1/2} W₀ Wε⁻¹ F₀‖ ^ 2`. -/
theorem eval_zero_bellmanNodePoly {d : ℕ} (A₀ W₀ : Matrix (Fin d) (Fin d) ℂ)
    {Wε : Matrix (Fin d) (Fin d) ℂ} (hWε : Wε.PosDef) (M₀ : Matrix (Fin d) (Fin d) ℂ)
    (F₀ : EuclideanSpace ℂ (Fin d)) :
    (bellmanNodePoly A₀ W₀ Wε M₀ F₀).eval 0 =
      ((‖(CFC.sqrt A₀).toEuclideanLin
        (W₀.toEuclideanLin (Wε⁻¹.toEuclideanLin F₀))‖ ^ 2 : ℝ) : ℂ) := by
  have h0 := eval_bellmanNodePoly_real_eq A₀ W₀ Wε M₀ F₀ 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.adjugate_one, Matrix.mul_one] at h0
  set S := CFC.sqrt Wε
  have hSS : S * S = Wε := CFC.sqrt_mul_sqrt_self Wε hWε.posSemidef.nonneg
  have hS_unit : IsUnit S.det := by
    have hdet : S.det * S.det = Wε.det := by rw [← det_mul, hSS]
    exact isUnit_iff_ne_zero.mpr fun h0det ↦ by
      rw [h0det, zero_mul] at hdet
      exact ((isUnit_iff_ne_zero).mp ((isUnit_iff_isUnit_det Wε).mp hWε.isUnit)) hdet.symm
  have hSinv_sq : S⁻¹ * S⁻¹ = Wε⁻¹ := by
    rw [← hSS, Matrix.mul_inv_rev]
  have hmat : CFC.sqrt A₀ * W₀ * S⁻¹ * S⁻¹ = CFC.sqrt A₀ * W₀ * Wε⁻¹ := by
    rw [Matrix.mul_assoc (CFC.sqrt A₀ * W₀) S⁻¹ S⁻¹, hSinv_sq]
  rw [h0, hmat]
  simp only [← toEuclideanLin_mul_apply]

/-- Growth estimate for `bellmanNodePoly` along `t ≥ 0`: when `Wε > 0` and `0 ≤ M₀ ≤ Wε`,
`‖(bellmanNodePoly A₀ W₀ Wε M₀ F₀).eval t‖` is bounded above by
`(1 + t) ^ (2 * d) * ‖A₀^{1/2} W₀ (Wε + t M₀)⁻¹ F₀‖ ^ 2`. -/
theorem norm_eval_bellmanNodePoly_le {d : ℕ} (A₀ W₀ : Matrix (Fin d) (Fin d) ℂ)
    {Wε M₀ : Matrix (Fin d) (Fin d) ℂ} (hWε : Wε.PosDef) (hM₀ : M₀.PosSemidef)
    (hMW : M₀ ≤ Wε) (F₀ : EuclideanSpace ℂ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    ‖(bellmanNodePoly A₀ W₀ Wε M₀ F₀).eval (t : ℂ)‖ ≤
      (1 + t) ^ (2 * d) *
        ‖(CFC.sqrt A₀).toEuclideanLin
          (W₀.toEuclideanLin ((Wε + (t : ℂ) • M₀)⁻¹.toEuclideanLin F₀))‖ ^ 2 := by
  set S := CFC.sqrt Wε
  have hS_psd : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Wε)
  have hSS : S * S = Wε := CFC.sqrt_mul_sqrt_self Wε hWε.posSemidef.nonneg
  have hS_unit : IsUnit S.det := by
    have hdet : S.det * S.det = Wε.det := by rw [← det_mul, hSS]
    exact isUnit_iff_ne_zero.mpr fun h0det ↦ by
      rw [h0det, zero_mul] at hdet
      exact ((isUnit_iff_ne_zero).mp ((isUnit_iff_isUnit_det Wε).mp hWε.isUnit)) hdet.symm
  have hSinv_herm : (S⁻¹).IsHermitian := hS_psd.isHermitian.inv
  set Mtilde := S⁻¹ * M₀ * S⁻¹
  have hMt_psd : Mtilde.PosSemidef := by
    change (S⁻¹ * M₀ * S⁻¹).PosSemidef
    nth_rw 1 [← hSinv_herm.eq]
    exact hM₀.conjTranspose_mul_mul_same S⁻¹
  have hMt_le_one : Mtilde ≤ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Matrix.le_iff]
    have hSW : S⁻¹ * Wε * S⁻¹ = 1 := by
      rw [← hSS, ← Matrix.mul_assoc S⁻¹ S S, nonsing_inv_mul S hS_unit, Matrix.one_mul,
        mul_nonsing_inv S hS_unit]
    have hcong : (1 : Matrix (Fin d) (Fin d) ℂ) - Mtilde = (S⁻¹)ᴴ * (Wε - M₀) * S⁻¹ := by
      rw [hSinv_herm.eq, Matrix.mul_sub, Matrix.sub_mul, hSW]
    rw [hcong]
    exact (Matrix.le_iff.mp hMW).conjTranspose_mul_mul_same S⁻¹
  set Q := (1 : Matrix (Fin d) (Fin d) ℂ) + (t : ℂ) • Mtilde
  have htM_psd : ((t : ℂ) • Mtilde).PosSemidef := posSemidef_coe_smul ht hMt_psd
  have hQ_psd : Q.PosSemidef := PosSemidef.one.add htM_psd
  have hdet_lo : (1 : ℂ) ≤ Q.det := htM_psd.one_le_det_one_add
  have hQ_le : Q ≤ ((1 + t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have ht_le : (t : ℂ) • Mtilde ≤ (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact posSemidef_coe_smul ht (Matrix.le_iff.mp hMt_le_one)
    calc Q = 1 + (t : ℂ) • Mtilde := rfl
      _ ≤ 1 + (t : ℂ) • 1 := add_le_add_right ht_le 1
      _ = ((1 + t : ℝ) : ℂ) • 1 := by simp [add_smul]
  have hdet_hi : Q.det ≤ (((1 + t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det :=
    hQ_psd.det_le_det hQ_le
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.ofReal_pow] at hdet_hi
  have hre_lo : 1 ≤ Q.det.re := by simpa only [Complex.one_re] using Complex.re_le_re hdet_lo
  have hre_hi : Q.det.re ≤ (1 + t) ^ d := by
    simpa only [Complex.ofReal_re] using Complex.re_le_re hdet_hi
  have hQdet_norm : ‖Q.det‖ = Q.det.re := by
    simpa only [Complex.ofReal_re] using
      congrArg Complex.re (Complex.norm_of_nonneg' (zero_le_one.trans hdet_lo))
  have hQ_unit : IsUnit Q.det :=
    isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (by linarith))
  have hadj_eq : Q.adjugate = Q.det • Q⁻¹ := by
    calc Q.adjugate = Q.adjugate * (Q * Q⁻¹) := by rw [mul_nonsing_inv Q hQ_unit, Matrix.mul_one]
      _ = (Q.adjugate * Q) * Q⁻¹ := by rw [Matrix.mul_assoc]
      _ = Q.det • Q⁻¹ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hSQS : S * Q * S = Wε + (t : ℂ) • M₀ := by
    simp only [Q, Mtilde, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSS, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 2
    calc S * (S⁻¹ * M₀ * S⁻¹) * S = (S * S⁻¹) * M₀ * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = M₀ := by rw [mul_nonsing_inv S hS_unit, nonsing_inv_mul S hS_unit, Matrix.one_mul,
          Matrix.mul_one]
  have hSQS_inv : (Wε + (t : ℂ) • M₀)⁻¹ = S⁻¹ * Q⁻¹ * S⁻¹ := by
    rw [← hSQS]
    let _ : Invertible S := (isUnit_iff_isUnit_det S).mpr hS_unit |>.invertible
    let _ : Invertible Q := (isUnit_iff_isUnit_det Q).mpr hQ_unit |>.invertible
    apply Matrix.inv_eq_right_inv
    calc (S * Q * S) * (S⁻¹ * Q⁻¹ * S⁻¹)
        = S * (Q * ((S * S⁻¹) * Q⁻¹)) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [mul_nonsing_inv S hS_unit, Matrix.one_mul, mul_nonsing_inv Q hQ_unit,
            Matrix.mul_one, mul_nonsing_inv S hS_unit]
  have hmat : CFC.sqrt A₀ * W₀ * S⁻¹ * Q.adjugate * S⁻¹ =
      Q.det • (CFC.sqrt A₀ * W₀ * (Wε + (t : ℂ) • M₀)⁻¹) := by
    rw [hadj_eq, Matrix.mul_smul, Matrix.smul_mul, hSQS_inv]
    simp only [Matrix.mul_assoc]
  rw [eval_bellmanNodePoly_real_eq, hmat, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
    map_smul, LinearMap.smul_apply, norm_smul, mul_pow, hQdet_norm]
  simp only [← toEuclideanLin_mul_apply]
  have hpow : Q.det.re ^ 2 ≤ (1 + t) ^ (2 * d) := by
    calc Q.det.re ^ 2 ≤ ((1 + t) ^ d) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hre_hi 2
      _ = (1 + t) ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
  exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

end AdjugatePolynomial

end Matrix

/-! ### Section 3: Measure-Theoretic Cube Integrals, Leaf Bound, and Resolvent Limits -/

namespace MeasureTheory

section CubeIntegralsAndLimits

private noncomputable def evalEuclideanCLMComplex {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A.toEuclideanLin v
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r A ↦ by ext i; simp [Matrix.toLpLin_apply, Matrix.smul_mulVec] }

private lemma evalEuclideanCLMComplex_apply {d : ℕ} (v : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    evalEuclideanCLMComplex v A = A.toEuclideanLin v := rfl

private lemma setIntegral_toEuclideanLin_complex {α : Type*} [MeasurableSpace α] {τ : Measure α}
    {d : ℕ} {W : α → Matrix (Fin d) (Fin d) ℂ} {E : Set α} (hW : IntegrableOn W E τ)
    (v : EuclideanSpace ℂ (Fin d)) :
    (∫ x in E, W x ∂τ).toEuclideanLin v = ∫ x in E, (W x).toEuclideanLin v ∂τ := by
  simpa only [evalEuclideanCLMComplex_apply] using
    ((evalEuclideanCLMComplex v).integral_comp_comm hW).symm

private noncomputable def reInnerLeftCLM {d : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ u).restrictScalars ℝ)

private lemma reInnerLeftCLM_apply {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    reInnerLeftCLM u v = (⟪u, v⟫_ℂ).re := rfl

private lemma re_inner_setIntegral_complex {α : Type*} [MeasurableSpace α] {τ : Measure α}
    {d : ℕ} {F : α → EuclideanSpace ℂ (Fin d)} {E : Set α} (hF : IntegrableOn F E τ)
    (u : EuclideanSpace ℂ (Fin d)) :
    (⟪u, ∫ x in E, F x ∂τ⟫_ℂ).re = ∫ x in E, (⟪u, F x⟫_ℂ).re ∂τ :=
  ((reInnerLeftCLM u).integral_comp_comm hF).symm

private lemma inner_setIntegral_complex {α : Type*} [MeasurableSpace α] {τ : Measure α}
    {d : ℕ} {F : α → EuclideanSpace ℂ (Fin d)} {E : Set α} (hF : IntegrableOn F E τ)
    (u : EuclideanSpace ℂ (Fin d)) :
    ⟪u, ∫ x in E, F x ∂τ⟫_ℂ = ∫ x in E, ⟪u, F x⟫_ℂ ∂τ :=
  (((innerSL ℂ u).restrictScalars ℝ).integral_comp_comm hF).symm

private lemma norm_cfcSqrt_sq_eq_norm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : ‖CFC.sqrt A‖ ^ 2 = ‖A‖ := by
  have hS_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSS : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    rw [hS_herm.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hSS]

private lemma norm_cfcSqrt_toEuclideanLin_le_half_add {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℂ (Fin d)) :
    ‖(CFC.sqrt A).toEuclideanLin v‖ ≤ (1 / 2 : ℝ) * (‖A‖ + ‖v‖ ^ 2) := by
  have h1 : ‖(CFC.sqrt A).toEuclideanLin v‖ ≤ ‖CFC.sqrt A‖ * ‖v‖ :=
    (CFC.sqrt A).l2_opNorm_mulVec v
  have hsq := norm_cfcSqrt_sq_eq_norm hA
  have h2 : 2 * (‖CFC.sqrt A‖ * ‖v‖) ≤ ‖CFC.sqrt A‖ ^ 2 + ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (‖CFC.sqrt A‖ - ‖v‖)]
  linarith

/-- Measurability of the matrix square root `x ↦ CFC.sqrt (W x)` for a measurable complex matrix
field `W`. -/
theorem measurable_cfcSqrt_matrix {α : Type*} [MeasurableSpace α] {d : ℕ}
    {W : α → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W) :
    Measurable fun x ↦ CFC.sqrt (W x) :=
  CFC.measurable_sqrt.comp hW_meas

/-- The set integral of an integrable pointwise positive-semidefinite complex matrix field is
positive semidefinite. -/
theorem posSemidef_setIntegral_matrix_complex {α : Type*} [MeasurableSpace α] {τ : Measure α}
    {d : ℕ} {W : α → Matrix (Fin d) (Fin d) ℂ} {E : Set α} (hW_int : IntegrableOn W E τ)
    (hW_psd : ∀ x, (W x).PosSemidef) :
    (∫ x in E, W x ∂τ).PosSemidef := by
  let L : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ Aᴴ
        map_add' := Matrix.conjTranspose_add
        map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul, Complex.conj_ofReal] }
  have hHerm : (∫ x in E, W x ∂τ).IsHermitian := by
    change L (∫ x in E, W x ∂τ) = ∫ x in E, W x ∂τ
    rw [← L.integral_comp_comm hW_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hW_psd x).isHermitian.eq)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v
  have hdot : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      M.IsHermitian → star v ⬝ᵥ M *ᵥ v = (((⟪u, M.toEuclideanLin u⟫_ℂ).re : ℝ) : ℂ) := by
    intro M hM
    have heq : star v ⬝ᵥ M *ᵥ v = ⟪u, M.toEuclideanLin u⟫_ℂ := by
      simp only [u, PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
        dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have him : (star v ⬝ᵥ M *ᵥ v).im = 0 := hM.im_star_dotProduct_mulVec_self v
    rw [heq] at him ⊢
    exact Complex.ext rfl him
  rw [hdot _ hHerm, ← RCLike.ofReal_eq_complex_ofReal, RCLike.ofReal_nonneg]
  have hF_int : IntegrableOn (fun x ↦ (W x).toEuclideanLin u) E τ :=
    (evalEuclideanCLMComplex u).integrable_comp hW_int
  rw [setIntegral_toEuclideanLin_complex hW_int u, re_inner_setIntegral_complex hF_int u]
  refine integral_nonneg fun x ↦ ?_
  have hnonneg := (hW_psd x).re_dotProduct_nonneg v
  have heq : ⟪u, (W x).toEuclideanLin u⟫_ℂ = star v ⬝ᵥ W x *ᵥ v := by
    simp only [u, PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
      dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rwa [RCLike.re_eq_complex_re, ← heq] at hnonneg

/-- Set integrability of `x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)` on `E` when `W` is integrable
on `E` and `g ∈ L²(τ)`. -/
theorem integrableOn_cfcSqrt_toEuclideanLin {α : Type*} [MeasurableSpace α] {τ : Measure α}
    {d : ℕ} {W : α → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef) {E : Set α} (hW_int : IntegrableOn W E τ)
    {g : α → EuclideanSpace ℂ (Fin d)} (hg : MemLp g 2 τ) :
    IntegrableOn (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) E τ := by
  have hSqrt : Measurable fun x ↦ CFC.sqrt (W x) := measurable_cfcSqrt_matrix hW_meas
  have haesm_all : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) τ := by
    have hcomp := Matrix.continuous_uncurry_toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
      |>.comp_aestronglyMeasurable
        (hSqrt.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
    simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using hcomp
  have hg_sq : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) E τ :=
    (hg.integrable_norm_pow (by norm_num)).integrableOn
  have hdom : Integrable (fun x ↦ (1 / 2 : ℝ) * (‖W x‖ + ‖g x‖ ^ 2)) (τ.restrict E) :=
    (hW_int.norm.add hg_sq).const_mul (1 / 2 : ℝ)
  exact hdom.mono' haesm_all.restrict (Filter.Eventually.of_forall fun x ↦
    norm_cfcSqrt_toEuclideanLin_le_half_add (hW_psd x) (g x))

/-- Set integrability of `x ↦ (W x).toEuclideanLin (f x)` on `E` when `W` is integrable on `E` and
`x ↦ ‖(CFC.sqrt (W x)).toEuclideanLin (f x)‖ ^ 2` is `τ`-integrable. -/
theorem integrableOn_toEuclideanLin_of_integrable_norm_cfcSqrt_sq {α : Type*}
    [MeasurableSpace α] {τ : Measure α} {d : ℕ} {W : α → Matrix (Fin d) (Fin d) ℂ}
    (hW_meas : Measurable W) (hW_psd : ∀ x, (W x).PosSemidef) {E : Set α}
    (hW_int : IntegrableOn W E τ) {f : α → EuclideanSpace ℂ (Fin d)}
    (hf_meas : AEStronglyMeasurable f τ)
    (hf_int : Integrable (fun x ↦ ‖(CFC.sqrt (W x)).toEuclideanLin (f x)‖ ^ 2) τ) :
    IntegrableOn (fun x ↦ (W x).toEuclideanLin (f x)) E τ := by
  set h : α → EuclideanSpace ℂ (Fin d) := fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (f x)
  have haesm_all : AEStronglyMeasurable (fun x ↦ (W x).toEuclideanLin (f x)) τ := by
    have hcomp := Matrix.continuous_uncurry_toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
      |>.comp_aestronglyMeasurable (hW_meas.aestronglyMeasurable.prodMk hf_meas)
    simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using hcomp
  have hdom : Integrable (fun x ↦ (1 / 2 : ℝ) * (‖W x‖ + ‖h x‖ ^ 2)) (τ.restrict E) :=
    (hW_int.norm.add hf_int.integrableOn).const_mul (1 / 2 : ℝ)
  refine hdom.mono' haesm_all.restrict (Filter.Eventually.of_forall fun x ↦ ?_)
  have hfact : (W x).toEuclideanLin (f x) = (CFC.sqrt (W x)).toEuclideanLin (h x) := by
    have hSS := CFC.sqrt_mul_sqrt_self (W x) (hW_psd x).nonneg
    conv_lhs => rw [← hSS]
    simp only [h, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hfact]
  exact norm_cfcSqrt_toEuclideanLin_le_half_add (hW_psd x) (h x)

private lemma re_inner_cfcSqrt_sq_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℂ (Fin d)) :
    (⟪u, A.toEuclideanLin u⟫_ℂ).re = ‖(CFC.sqrt A).toEuclideanLin u‖ ^ 2 := by
  have hS_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hSS : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
    rw [hS_herm.eq, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have h1 := (CFC.sqrt A).inner_toEuclideanLin_toEuclideanLin 1 u
  rw [Matrix.mul_one, hSS] at h1
  have hone : (1 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin ((CFC.sqrt A).toEuclideanLin u) =
      (CFC.sqrt A).toEuclideanLin u := by
    ext i; simp
  rw [hone, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ⟪u, A.toEuclideanLin u⟫_ℂ = ((‖(CFC.sqrt A).toEuclideanLin u‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast h1.symm
  rw [h2, Complex.ofReal_re]

private lemma inner_hermitian_left_complex {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (x y : EuclideanSpace ℂ (Fin d)) :
    ⟪M.toEuclideanLin x, y⟫_ℂ = ⟪x, M.toEuclideanLin y⟫_ℂ := by
  conv_lhs => rw [← hM.eq, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]

private lemma euclidean_real_smul_complex {d : ℕ} (r : ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    r • v = (r : ℂ) • v := by
  ext i; simp [Complex.real_smul]

/-- Regularized leaf Cauchy–Schwarz bound: for a measurable set `E` with `volE > 0`, `ε > 0`,
`M_E ≥ 0`, and `t ≥ 0`, `W_E + ε • 1 + t • M_E` is positive definite and
`volE * Re ⟪F_E, (W_E + ε • 1 + t • M_E)⁻¹ F_E⟫ ≤ ∫ x in E, ‖g x‖ ^ 2 ∂τ`. -/
theorem mul_re_inner_inv_add_smul_le_setIntegral_norm_sq {α : Type*} [MeasurableSpace α]
    {τ : Measure α} {d : ℕ} {W : α → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef) {E : Set α} (hE : MeasurableSet E) {volE : ℝ}
    (hvol : 0 < volE) (hW_int : IntegrableOn W E τ)
    {g : α → EuclideanSpace ℂ (Fin d)} (hg : MemLp g 2 τ) {ε : ℝ} (hε : 0 < ε)
    {M_E : Matrix (Fin d) (Fin d) ℂ} (hM_E : M_E.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    let W_E := volE⁻¹ • ∫ x in E, W x ∂τ
    let F_E := volE⁻¹ • ∫ x in E, (CFC.sqrt (W x)).toEuclideanLin (g x) ∂τ
    (W_E + (ε : ℂ) • 1 + (t : ℂ) • M_E).PosDef ∧
      volE * (⟪F_E, (W_E + (ε : ℂ) • 1 + (t : ℂ) • M_E)⁻¹.toEuclideanLin F_E⟫_ℂ).re ≤
        ∫ x in E, ‖g x‖ ^ 2 ∂τ := by
  intro W_E F_E
  have hWE_psd : W_E.PosSemidef :=
    (posSemidef_setIntegral_matrix_complex hW_int hW_psd).smul (inv_nonneg.mpr hvol.le)
  have hε_pd : ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hε)
  have htM_psd : ((t : ℂ) • M_E).PosSemidef := hM_E.smul (RCLike.ofReal_nonneg.mpr ht)
  set Y := W_E + (ε : ℂ) • 1 + (t : ℂ) • M_E
  have hY_pd : Y.PosDef := (hε_pd.posSemidef_add hWE_psd).add_posSemidef htM_psd
  refine ⟨hY_pd, ?_⟩
  set u := Y⁻¹.toEuclideanLin F_E
  have hYu : Y.toEuclideanLin u = F_E := by
    have hmul : Y * Y⁻¹ = 1 :=
      Matrix.mul_nonsing_inv Y ((Matrix.isUnit_iff_isUnit_det Y).mp hY_pd.isUnit)
    have hcomp : Y.toEuclideanLin (Y⁻¹.toEuclideanLin F_E) = (Y * Y⁻¹).toEuclideanLin F_E := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hcomp, hmul]; ext i; simp
  have hF_int : IntegrableOn (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) E τ :=
    integrableOn_cfcSqrt_toEuclideanLin hW_meas hW_psd hW_int hg
  have hg_int : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) E τ :=
    (hg.integrable_norm_pow (by norm_num)).integrableOn
  have hWu_int : IntegrableOn (fun x ↦ (⟪u, (W x).toEuclideanLin u⟫_ℂ).re) E τ :=
    (reInnerLeftCLM u).integrable_comp ((evalEuclideanCLMComplex u).integrable_comp hW_int)
  have hcross_int :
      IntegrableOn (fun x ↦ (⟪u, (CFC.sqrt (W x)).toEuclideanLin (g x)⟫_ℂ).re) E τ :=
    (reInnerLeftCLM u).integrable_comp hF_int
  have hpt : ∀ x ∈ E, 0 ≤ ‖g x‖ ^ 2 - 2 * (⟪u, (CFC.sqrt (W x)).toEuclideanLin (g x)⟫_ℂ).re +
      (⟪u, (W x).toEuclideanLin u⟫_ℂ).re := by
    intro x _
    have hS_herm : (CFC.sqrt (W x)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (W x))).isHermitian
    have hnorm : 0 ≤ ‖g x - (CFC.sqrt (W x)).toEuclideanLin u‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, ← re_inner_cfcSqrt_sq_eq (hW_psd x) u]
      at hnorm
    have hinner : (⟪g x, (CFC.sqrt (W x)).toEuclideanLin u⟫_ℂ).re =
        (⟪u, (CFC.sqrt (W x)).toEuclideanLin (g x)⟫_ℂ).re := by
      rw [← inner_hermitian_left_complex hS_herm (g x) u,
        ← inner_conj_symm ((CFC.sqrt (W x)).toEuclideanLin (g x)) u, Complex.conj_re]
    linarith
  have hint_nn : 0 ≤ ∫ x in E,
      (‖g x‖ ^ 2 - 2 * (⟪u, (CFC.sqrt (W x)).toEuclideanLin (g x)⟫_ℂ).re +
        (⟪u, (W x).toEuclideanLin u⟫_ℂ).re) ∂τ :=
    setIntegral_nonneg hE hpt
  have hsub_int : IntegrableOn
      (fun x ↦ ‖g x‖ ^ 2 - 2 * (⟪u, (CFC.sqrt (W x)).toEuclideanLin (g x)⟫_ℂ).re) E τ :=
    hg_int.sub (hcross_int.const_mul 2)
  rw [integral_add hsub_int hWu_int,
    integral_sub hg_int (hcross_int.const_mul 2), integral_const_mul] at hint_nn
  have hcross_eq : ∫ x in E, (⟪u, (CFC.sqrt (W x)).toEuclideanLin (g x)⟫_ℂ).re ∂τ =
      volE * (⟪F_E, u⟫_ℂ).re := by
    rw [← re_inner_setIntegral_complex hF_int u]
    have hFE_eq : ∫ x in E, (CFC.sqrt (W x)).toEuclideanLin (g x) ∂τ = volE • F_E := by
      simp [F_E, smul_smul, mul_inv_cancel₀ hvol.ne']
    rw [hFE_eq, euclidean_real_smul_complex, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← inner_conj_symm u F_E, Complex.conj_re]
  have hWu_eq : ∫ x in E, (⟪u, (W x).toEuclideanLin u⟫_ℂ).re ∂τ =
      volE * (⟪u, W_E.toEuclideanLin u⟫_ℂ).re := by
    have hWu_vec_int : IntegrableOn (fun x ↦ (W x).toEuclideanLin u) E τ :=
      (evalEuclideanCLMComplex u).integrable_comp hW_int
    rw [← re_inner_setIntegral_complex hWu_vec_int u,
      ← setIntegral_toEuclideanLin_complex hW_int u]
    have hWE_eq : ∫ x in E, W x ∂τ = volE • W_E := by
      simp [W_E, smul_smul, mul_inv_cancel₀ hvol.ne']
    have hsmul : (volE • W_E).toEuclideanLin u = volE • W_E.toEuclideanLin u :=
      (evalEuclideanCLMComplex u).map_smul volE W_E
    rw [hWE_eq, hsmul, euclidean_real_smul_complex, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hWE_le_Y : (⟪u, W_E.toEuclideanLin u⟫_ℂ).re ≤ (⟪F_E, u⟫_ℂ).re := by
    have hrem_psd : (Y - W_E).PosSemidef := by
      have heq : Y - W_E = (ε : ℂ) • 1 + (t : ℂ) • M_E := by simp [Y, add_assoc]
      rw [heq]
      exact hε_pd.posSemidef.add htM_psd
    have hsub : 0 ≤ (⟪u, (Y - W_E).toEuclideanLin u⟫_ℂ).re := by
      have heq : ⟪u, (Y - W_E).toEuclideanLin u⟫_ℂ = star u.ofLp ⬝ᵥ (Y - W_E) *ᵥ u.ofLp := by
        simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
          dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h := hrem_psd.re_dotProduct_nonneg u.ofLp
      rwa [RCLike.re_eq_complex_re, ← heq] at h
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re, hYu,
      ← inner_conj_symm u F_E, Complex.conj_re] at hsub
    linarith
  have hvol_le : volE * (⟪u, W_E.toEuclideanLin u⟫_ℂ).re ≤ volE * (⟪F_E, u⟫_ℂ).re :=
    mul_le_mul_of_nonneg_left hWE_le_Y hvol.le
  linarith

private lemma norm_mul_inv_add_smul_le {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.PosSemidef) {ε : ℝ} (hε : 0 < ε) (v : EuclideanSpace ℂ (Fin d)) :
    ‖T.toEuclideanLin ((T + (ε : ℂ) • 1)⁻¹.toEuclideanLin v)‖ ≤ ‖v‖ := by
  have hε_pd : ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hε)
  have hTp : (T + (ε : ℂ) • 1).PosDef := hε_pd.posSemidef_add hT
  set u := (T + (ε : ℂ) • 1)⁻¹.toEuclideanLin v
  have hv_eq : v = T.toEuclideanLin u + ε • u := by
    have hmul : (T + (ε : ℂ) • 1) * (T + (ε : ℂ) • 1)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hTp.isUnit)
    have h1 : (T + (ε : ℂ) • 1).toEuclideanLin u = v := by
      have hcomp : (T + (ε : ℂ) • 1).toEuclideanLin ((T + (ε : ℂ) • 1)⁻¹.toEuclideanLin v) =
          ((T + (ε : ℂ) • 1) * (T + (ε : ℂ) • 1)⁻¹).toEuclideanLin v := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hcomp, hmul]; ext i; simp
    rw [← h1, map_add, LinearMap.add_apply]
    congr 1
    ext i; simp [Matrix.smul_mulVec, Complex.real_smul]
  have hsq : ‖T.toEuclideanLin u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [hv_eq, norm_add_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, norm_smul, Real.norm_of_nonneg hε.le]
    have hinner_nn : 0 ≤ (⟪T.toEuclideanLin u, ε • u⟫_ℂ).re := by
      rw [euclidean_real_smul_complex, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, inner_hermitian_left_complex hT.isHermitian u u,
        re_inner_cfcSqrt_sq_eq hT u]
      positivity
    nlinarith [sq_nonneg (ε * ‖u‖)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma tendsto_mul_inv_add_smul_of_mem_range {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.PosSemidef) {y : EuclideanSpace ℂ (Fin d)} (hy : y ∈ LinearMap.range T.toEuclideanLin) :
    Filter.Tendsto
      (fun ε : ℝ ↦ T.toEuclideanLin ((T + (ε : ℂ) • 1)⁻¹.toEuclideanLin y))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 y) := by
  obtain ⟨z, rfl⟩ := hy
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ ε * ‖z‖) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    simpa only [zero_mul] using hid.mul_const ‖z‖
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hδ)] with ε hε hεz
  simp only [Set.mem_Ioi] at hε
  rw [dist_eq_norm, norm_sub_rev]
  have hε_pd : ((ε : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hε)
  have hTp : (T + (ε : ℂ) • 1).PosDef := hε_pd.posSemidef_add hT
  let _ : Invertible (T + (ε : ℂ) • 1) := hTp.isUnit.invertible
  have hdiff_mat : T - T * (T + (ε : ℂ) • 1)⁻¹ * T = (ε : ℂ) • (T * (T + (ε : ℂ) • 1)⁻¹) := by
    calc T - T * (T + (ε : ℂ) • 1)⁻¹ * T
        = T * ((T + (ε : ℂ) • 1)⁻¹ * (T + (ε : ℂ) • 1)) - T * (T + (ε : ℂ) • 1)⁻¹ * T := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
      _ = T * (T + (ε : ℂ) • 1)⁻¹ * ((T + (ε : ℂ) • 1) - T) := by
            rw [Matrix.mul_sub, Matrix.mul_assoc T (T + (ε : ℂ) • 1)⁻¹ (T + (ε : ℂ) • 1)]
      _ = (ε : ℂ) • (T * (T + (ε : ℂ) • 1)⁻¹) := by
            rw [add_sub_cancel_left, Matrix.mul_smul, Matrix.mul_one]
  have hvec : T.toEuclideanLin z -
      T.toEuclideanLin ((T + (ε : ℂ) • 1)⁻¹.toEuclideanLin (T.toEuclideanLin z)) =
      (ε : ℂ) • T.toEuclideanLin ((T + (ε : ℂ) • 1)⁻¹.toEuclideanLin z) := by
    have hlhs : T.toEuclideanLin z -
        T.toEuclideanLin ((T + (ε : ℂ) • 1)⁻¹.toEuclideanLin (T.toEuclideanLin z)) =
        (T - T * (T + (ε : ℂ) • 1)⁻¹ * T).toEuclideanLin z := by
      ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hlhs, hdiff_mat, map_smul, LinearMap.smul_apply]
    congr 1; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hvec, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  exact (mul_le_mul_of_nonneg_left (norm_mul_inv_add_smul_le hT hε z) hε.le).trans_lt hεz

private lemma mem_range_of_mem_ker_orthogonal {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.IsHermitian) {y : EuclideanSpace ℂ (Fin d)}
    (hy : y ∈ (LinearMap.ker T.toEuclideanLin)ᗮ) :
    y ∈ LinearMap.range T.toEuclideanLin := by
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := LinearMap.range T.toEuclideanLin
  have _ : Submodule.HasOrthogonalProjection K := inferInstance
  obtain ⟨p, hp, q, hq, rfl⟩ := K.exists_add_mem_mem_orthogonal y
  have hq_ker : q ∈ LinearMap.ker T.toEuclideanLin := by
    rw [LinearMap.mem_ker]
    have hself : ⟪T.toEuclideanLin q, T.toEuclideanLin q⟫_ℂ = 0 := by
      have hTq2_mem : T.toEuclideanLin (T.toEuclideanLin q) ∈ K := ⟨T.toEuclideanLin q, rfl⟩
      have h1 : ⟪T.toEuclideanLin (T.toEuclideanLin q), q⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal K q).mp hq _ hTq2_mem
      rwa [inner_hermitian_left_complex hT (T.toEuclideanLin q) q] at h1
    exact inner_self_eq_zero.mp hself
  have hqp : ⟪q, p⟫_ℂ = 0 := by
    have hpq : ⟪p, q⟫_ℂ = 0 := (Submodule.mem_orthogonal K q).mp hq p hp
    rw [← inner_conj_symm q p, hpq, map_zero]
  have hq_sum : ⟪q, p + q⟫_ℂ = 0 := (Submodule.mem_orthogonal _ (p + q)).mp hy q hq_ker
  rw [inner_add_right, hqp, zero_add] at hq_sum
  rw [inner_self_eq_zero.mp hq_sum, add_zero]
  exact hp

/-- Cube-average range convergence as `ε → 0⁺`: for `W_E = volE⁻¹ • ∫_E W` and
`F_E = volE⁻¹ • ∫_E W^{1/2} g`, `W_E (W_E + ε • 1)⁻¹ F_E → F_E` as `ε → 0⁺`. -/
theorem tendsto_mul_inv_add_smul_cubeAvg {α : Type*} [MeasurableSpace α] {τ : Measure α}
    {d : ℕ} {W : α → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef) {E : Set α} {volE : ℝ} (hvol : 0 < volE)
    (hW_int : IntegrableOn W E τ) {g : α → EuclideanSpace ℂ (Fin d)} (hg : MemLp g 2 τ) :
    let W_E := volE⁻¹ • ∫ x in E, W x ∂τ
    let F_E := volE⁻¹ • ∫ x in E, (CFC.sqrt (W x)).toEuclideanLin (g x) ∂τ
    Filter.Tendsto
      (fun ε : ℝ ↦ W_E.toEuclideanLin ((W_E + (ε : ℂ) • 1)⁻¹.toEuclideanLin F_E))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 F_E) := by
  intro W_E F_E
  have hWE_psd : W_E.PosSemidef :=
    (posSemidef_setIntegral_matrix_complex hW_int hW_psd).smul (inv_nonneg.mpr hvol.le)
  refine tendsto_mul_inv_add_smul_of_mem_range hWE_psd
    (mem_range_of_mem_ker_orthogonal hWE_psd.isHermitian ?_)
  rw [Submodule.mem_orthogonal]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hv_int_zero : ∫ x in E, ‖(CFC.sqrt (W x)).toEuclideanLin v‖ ^ 2 ∂τ = 0 := by
    have h1 : (⟪v, W_E.toEuclideanLin v⟫_ℂ).re = 0 := by rw [hv, inner_zero_right, Complex.zero_re]
    have hsmul : W_E.toEuclideanLin v = volE⁻¹ • (∫ x in E, W x ∂τ).toEuclideanLin v :=
      (evalEuclideanCLMComplex v).map_smul volE⁻¹ (∫ x in E, W x ∂τ)
    have hWu_vec_int : IntegrableOn (fun x ↦ (W x).toEuclideanLin v) E τ :=
      (evalEuclideanCLMComplex v).integrable_comp hW_int
    rw [hsmul, euclidean_real_smul_complex, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, setIntegral_toEuclideanLin_complex hW_int v,
      re_inner_setIntegral_complex hWu_vec_int v] at h1
    have h2 : ∫ x in E, (⟪v, (W x).toEuclideanLin v⟫_ℂ).re ∂τ = 0 :=
      (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hvol.ne')
    simpa only [re_inner_cfcSqrt_sq_eq (hW_psd _) v] using h2
  have hv_sq_int : IntegrableOn (fun x ↦ ‖(CFC.sqrt (W x)).toEuclideanLin v‖ ^ 2) E τ := by
    have hcomp : IntegrableOn (fun x ↦ reInnerLeftCLM v (evalEuclideanCLMComplex v (W x))) E τ :=
      (reInnerLeftCLM v).integrable_comp ((evalEuclideanCLMComplex v).integrable_comp hW_int)
    exact hcomp.congr_fun_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [reInnerLeftCLM_apply, evalEuclideanCLMComplex_apply,
        re_inner_cfcSqrt_sq_eq (hW_psd x) v])
  have hv_ae : ∀ᵐ x ∂(τ.restrict E), (CFC.sqrt (W x)).toEuclideanLin v = 0 := by
    have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hv_sq_int).mp hv_int_zero
    filter_upwards [hae_sq] with x hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hF_int : IntegrableOn (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) E τ :=
    integrableOn_cfcSqrt_toEuclideanLin hW_meas hW_psd hW_int hg
  have hint0 : ∫ x in E, ⟪v, (CFC.sqrt (W x)).toEuclideanLin (g x)⟫_ℂ ∂τ = 0 := by
    refine integral_eq_zero_of_ae (hv_ae.mono fun x hx ↦ ?_)
    have hS_herm : (CFC.sqrt (W x)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (W x))).isHermitian
    change ⟪v, (CFC.sqrt (W x)).toEuclideanLin (g x)⟫_ℂ = 0
    rw [← inner_hermitian_left_complex hS_herm v (g x), hx, inner_zero_left]
  rw [show F_E = volE⁻¹ • ∫ x in E, (CFC.sqrt (W x)).toEuclideanLin (g x) ∂τ from rfl,
    euclidean_real_smul_complex, inner_smul_right, inner_setIntegral_complex hF_int v, hint0,
    mul_zero]

private lemma measurable_matrix_inv_complex {d : ℕ} :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℂ ↦ A⁻¹) := by
  rw [Matrix.measurable_iff]
  intro i j
  have hdet : Measurable (fun A : Matrix (Fin d) (Fin d) ℂ ↦ A.det) :=
    Continuous.measurable (by fun_prop)
  have hadj : Measurable (fun A : Matrix (Fin d) (Fin d) ℂ ↦ A.adjugate i j) := by
    have hc : Continuous (fun A : Matrix (Fin d) (Fin d) ℂ ↦ A.adjugate i j) := by
      simp only [Matrix.adjugate_apply]
      fun_prop
    exact hc.measurable
  have hformula : (fun A : Matrix (Fin d) (Fin d) ℂ ↦ A⁻¹ i j) =
      fun A ↦ (A.det)⁻¹ * A.adjugate i j := by
    ext A; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hformula]
  exact hdet.inv.mul hadj

/-- `τ`-a.e. strong measurability of the regularized resolvent test vector field
`f_δ x = (W x + δ • 1)⁻¹ (W(x)^{1/2} (g x))` for `g ∈ L²(τ)`. -/
theorem aestronglyMeasurable_weightedResolvent {α : Type*} [MeasurableSpace α] {τ : Measure α}
    {d : ℕ} {W : α → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    {g : α → EuclideanSpace ℂ (Fin d)} (hg : MemLp g 2 τ) (δ : ℝ) :
    AEStronglyMeasurable
      (fun x ↦ (W x + (δ : ℂ) • 1)⁻¹.toEuclideanLin
        ((CFC.sqrt (W x)).toEuclideanLin (g x))) τ := by
  have hinv_meas : Measurable fun x ↦ (W x + (δ : ℂ) • 1)⁻¹ :=
    measurable_matrix_inv_complex.comp (hW_meas.add measurable_const)
  have hSg : AEStronglyMeasurable (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (g x)) τ := by
    have hcomp := Matrix.continuous_uncurry_toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
      |>.comp_aestronglyMeasurable
        ((measurable_cfcSqrt_matrix hW_meas).aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
    simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using hcomp
  have hcomp := Matrix.continuous_uncurry_toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
    |>.comp_aestronglyMeasurable (hinv_meas.aestronglyMeasurable.prodMk hSg)
  simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using hcomp

private lemma cfcSqrt_weightedResolvent_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) {δ : ℝ} (hδ : 0 < δ) (v : EuclideanSpace ℂ (Fin d)) :
    (CFC.sqrt A).toEuclideanLin
      ((A + (δ : ℂ) • 1)⁻¹.toEuclideanLin ((CFC.sqrt A).toEuclideanLin v)) =
      A.toEuclideanLin ((A + (δ : ℂ) • 1)⁻¹.toEuclideanLin v) := by
  set S := CFC.sqrt A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hδ_pd : ((δ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef :=
    Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr hδ)
  have hAp : (A + (δ : ℂ) • 1).PosDef := hδ_pd.posSemidef_add hA
  let _ : Invertible (A + (δ : ℂ) • 1) := hAp.isUnit.invertible
  have hcomm_mat : S * (A + (δ : ℂ) • 1)⁻¹ * S = A * (A + (δ : ℂ) • 1)⁻¹ := by
    have h1 : (A + (δ : ℂ) • 1) * S = S * (A + (δ : ℂ) • 1) := by
      rw [← hSS]
      simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have h2 : S * (A + (δ : ℂ) • 1)⁻¹ = (A + (δ : ℂ) • 1)⁻¹ * S := by
      calc S * (A + (δ : ℂ) • 1)⁻¹
          = (A + (δ : ℂ) • 1)⁻¹ * ((A + (δ : ℂ) • 1) * S) * (A + (δ : ℂ) • 1)⁻¹ := by
              rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul]
        _ = (A + (δ : ℂ) • 1)⁻¹ * S := by
              rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
                Matrix.mul_one]
    have hA_comm : (A + (δ : ℂ) • 1)⁻¹ * A = A * (A + (δ : ℂ) • 1)⁻¹ := by
      calc (A + (δ : ℂ) • 1)⁻¹ * A
          = ((A + (δ : ℂ) • 1)⁻¹ * A) * ((A + (δ : ℂ) • 1) * (A + (δ : ℂ) • 1)⁻¹) := by
              rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
        _ = (A + (δ : ℂ) • 1)⁻¹ * (A * (A + (δ : ℂ) • 1)) * (A + (δ : ℂ) • 1)⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = A * (A + (δ : ℂ) • 1)⁻¹ := by
              have hc : A * (A + (δ : ℂ) • 1) = (A + (δ : ℂ) • 1) * A := by
                simp [Matrix.mul_add, Matrix.add_mul]
              rw [hc, ← Matrix.mul_assoc (A + (δ : ℂ) • 1)⁻¹, Matrix.inv_mul_of_invertible,
                Matrix.one_mul]
    rw [h2, Matrix.mul_assoc, hSS, hA_comm]
  have hlhs : S.toEuclideanLin ((A + (δ : ℂ) • 1)⁻¹.toEuclideanLin (S.toEuclideanLin v)) =
      (S * (A + (δ : ℂ) • 1)⁻¹ * S).toEuclideanLin v := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hrhs : A.toEuclideanLin ((A + (δ : ℂ) • 1)⁻¹.toEuclideanLin v) =
      (A * (A + (δ : ℂ) • 1)⁻¹).toEuclideanLin v := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hlhs, hrhs, hcomm_mat]

/-- Uniform weighted-$L^2$ integrability and norm bound for the regularized resolvent test vector
field `f_δ x = (W x + δ • 1)⁻¹ (W(x)^{1/2} (g x))` when `δ > 0` and `g ∈ L²(τ)`. -/
theorem integrable_norm_cfcSqrt_weightedResolvent_sq {α : Type*} [MeasurableSpace α]
    {τ : Measure α} {d : ℕ} {W : α → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef) {g : α → EuclideanSpace ℂ (Fin d)} (hg : MemLp g 2 τ)
    {δ : ℝ} (hδ : 0 < δ) :
    let f_δ := fun x ↦ (W x + (δ : ℂ) • 1)⁻¹.toEuclideanLin
      ((CFC.sqrt (W x)).toEuclideanLin (g x))
    Integrable (fun x ↦ ‖(CFC.sqrt (W x)).toEuclideanLin (f_δ x)‖ ^ 2) τ ∧
      ∫ x, ‖(CFC.sqrt (W x)).toEuclideanLin (f_δ x)‖ ^ 2 ∂τ ≤ ∫ x, ‖g x‖ ^ 2 ∂τ := by
  intro f_δ
  have hf_meas := aestronglyMeasurable_weightedResolvent hW_meas hg δ
  have hSf_meas : AEStronglyMeasurable
      (fun x ↦ (CFC.sqrt (W x)).toEuclideanLin (f_δ x)) τ := by
    have hcomp := Matrix.continuous_uncurry_toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
      |>.comp_aestronglyMeasurable
        ((measurable_cfcSqrt_matrix hW_meas).aestronglyMeasurable.prodMk hf_meas)
    simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using hcomp
  have hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) τ := hg.integrable_norm_pow (by norm_num)
  have hpt : ∀ x, ‖(CFC.sqrt (W x)).toEuclideanLin (f_δ x)‖ ^ 2 ≤ ‖g x‖ ^ 2 := by
    intro x
    rw [cfcSqrt_weightedResolvent_eq (hW_psd x) hδ (g x)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_inv_add_smul_le (hW_psd x) hδ (g x)) 2
  have hint : Integrable (fun x ↦ ‖(CFC.sqrt (W x)).toEuclideanLin (f_δ x)‖ ^ 2) τ := by
    refine hg_sq.mono' (hSf_meas.norm.pow 2) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  exact ⟨hint, integral_mono hint hg_sq hpt⟩

/-- Resolvent approximation on cube integrals as `δ → 0⁺`: for `g ∈ L²(τ)` and any set `E` with
`IntegrableOn W E τ`, `∫_E W (W + δ • 1)⁻¹ (W^{1/2} g) ∂τ → ∫_E W^{1/2} g ∂τ` as `δ → 0⁺`. -/
theorem tendsto_weighted_resolvent_approx {α : Type*} [MeasurableSpace α] {τ : Measure α}
    {d : ℕ} {W : α → Matrix (Fin d) (Fin d) ℂ} (hW_meas : Measurable W)
    (hW_psd : ∀ x, (W x).PosSemidef) {E : Set α} (hW_int : IntegrableOn W E τ)
    {g : α → EuclideanSpace ℂ (Fin d)} (hg : MemLp g 2 τ) :
    Filter.Tendsto
      (fun δ : ℝ ↦ ∫ x in E, (W x).toEuclideanLin
        ((W x + (δ : ℂ) • 1)⁻¹.toEuclideanLin ((CFC.sqrt (W x)).toEuclideanLin (g x))) ∂τ)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ x in E, (CFC.sqrt (W x)).toEuclideanLin (g x) ∂τ)) := by
  have hbound_int : Integrable (fun x ↦ ‖(CFC.sqrt (W x)).toEuclideanLin (g x)‖) (τ.restrict E) :=
    (integrableOn_cfcSqrt_toEuclideanLin hW_meas hW_psd hW_int hg).norm
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ‖(CFC.sqrt (W x)).toEuclideanLin (g x)‖) ?_ ?_ hbound_int ?_
  · filter_upwards [self_mem_nhdsWithin] with δ _
    have hf_meas := aestronglyMeasurable_weightedResolvent hW_meas hg δ
    have hcomp : AEStronglyMeasurable (fun x ↦ (W x).toEuclideanLin
        ((W x + (δ : ℂ) • 1)⁻¹.toEuclideanLin ((CFC.sqrt (W x)).toEuclideanLin (g x)))) τ := by
      simpa only [Function.comp_def, Matrix.toEuclideanCLM_apply] using
        Matrix.continuous_uncurry_toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
          |>.comp_aestronglyMeasurable (hW_meas.aestronglyMeasurable.prodMk hf_meas)
    exact hcomp.restrict
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp only [Set.mem_Ioi] at hδ
    exact Filter.Eventually.of_forall fun x ↦
      norm_mul_inv_add_smul_le (hW_psd x) hδ ((CFC.sqrt (W x)).toEuclideanLin (g x))
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hmem : (CFC.sqrt (W x)).toEuclideanLin (g x) ∈
        LinearMap.range (W x).toEuclideanLin := by
      rw [← (hW_psd x).range_toEuclideanLin_sqrt]
      exact ⟨g x, rfl⟩
    exact tendsto_mul_inv_add_smul_of_mem_range (hW_psd x) hmem

end CubeIntegralsAndLimits

end MeasureTheory

/-! ### Section 4: Concrete `Fin 2` Non-Vacuity Sanity Check -/

namespace Matrix

/-- Concrete `Fin 2` non-vacuity sanity check for `bellmanNodePoly`: for `A₀ = W₀ = Wε = 1`,
`M₀ = (1 / 2) • 1` on `Fin 2`, and `F₀ = e₀`, all positivity and Loewner hypotheses hold jointly,
`(bellmanNodePoly A₀ W₀ Wε M₀ F₀).eval 0 = 1 ≠ 0`, coefficients above degree `2` vanish, and the
real nonnegativity and `(1 + t) ^ 4` growth estimates hold for all `t ≥ 0`. -/
theorem bellmanNodePoly_fin_two_sanity :
    let A₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let W₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Wε : Matrix (Fin 2) (Fin 2) ℂ := 1
    let M₀ : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
    let F₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    A₀.PosSemidef ∧ W₀.PosSemidef ∧ Wε.PosDef ∧ M₀.PosSemidef ∧ M₀ ≤ Wε ∧
      (bellmanNodePoly A₀ W₀ Wε M₀ F₀).eval 0 = 1 ∧
      (∀ m, 2 < m → (bellmanNodePoly A₀ W₀ Wε M₀ F₀).coeff m = 0) ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ (bellmanNodePoly A₀ W₀ Wε M₀ F₀).eval (t : ℂ) ∧
        ‖(bellmanNodePoly A₀ W₀ Wε M₀ F₀).eval (t : ℂ)‖ ≤
          (1 + t) ^ 4 *
            ‖(CFC.sqrt A₀).toEuclideanLin
              (W₀.toEuclideanLin ((Wε + (t : ℂ) • M₀)⁻¹.toEuclideanLin F₀))‖ ^ 2) := by
  intro A₀ W₀ Wε M₀ F₀
  have hM₀_psd : M₀.PosSemidef :=
    PosSemidef.one.smul (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hMW : M₀ ≤ Wε := by
    rw [Matrix.le_iff]
    have heq : Wε - M₀ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [Wε, M₀, hij]; norm_num
    rw [heq]
    exact hM₀_psd
  have heval0 : (bellmanNodePoly A₀ W₀ Wε M₀ F₀).eval 0 = 1 := by
    rw [eval_zero_bellmanNodePoly A₀ W₀ PosDef.one M₀ F₀]
    have hsqrt1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := CFC.sqrt_one
    have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := inv_one
    have hvec : (CFC.sqrt A₀).toEuclideanLin (W₀.toEuclideanLin (Wε⁻¹.toEuclideanLin F₀)) = F₀ := by
      change (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin
        ((1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin
          ((1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹.toEuclideanLin F₀)) = F₀
      rw [hsqrt1, hinv1]
      ext i; simp
    rw [hvec]
    have hnorm : ‖F₀‖ = 1 := by simp [F₀, PiLp.norm_single]
    simp [hnorm]
  refine ⟨PosSemidef.one, PosSemidef.one, PosDef.one, hM₀_psd, hMW, heval0, ?_, ?_⟩
  · intro m hm
    exact coeff_bellmanNodePoly_eq_zero_of_gt (by decide) A₀ W₀ Wε M₀ F₀ (by omega)
  · intro t ht
    exact ⟨eval_bellmanNodePoly_nonneg A₀ W₀ Wε M₀ F₀ t,
      norm_eval_bellmanNodePoly_le A₀ W₀ PosDef.one hM₀_psd hMW F₀ ht⟩

end Matrix

end Papers.arxiv_2110_10730
