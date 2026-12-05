module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of the
   Bateman and Havelock functions of large order and argument", arXiv:2109.00529,
   https://arxiv.org/abs/2109.00529. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00529.NegativeIdentities

/-!
# Section 4 Large-Order Negative-Argument Asymptotics (Theorem 7) for `arXiv:2109.00529v1`

This module formalizes Section 4 (Theorem 7, Eqs. 4.1–4.5, ``–``) of
R. B. Paris, *The asymptotic expansion of the Bateman and Havelock functions of large order and
argument* (`arXiv:2109.00529v1`), building on the rectangle contour identities of
`Papers.arxiv_2109_00529.NegativeIdentities`:

1. `hasAllOrdersPoincareExpansion_vertical_saddle`: master all-orders vertical-saddle Poincaré
   expansion along $\Re(u) = \pi/2$ through $u_0^+ = \frac{\pi}{2} + i\beta(a)$.
2. `batemanK_neg_large_order_isBigO`: Theorem 7 Part 1 (Eq. 4.4, repaired with $\hat{A}_{2k}(-a)$),
   together with Case-1 erratum disproof `not_batemanK_neg_large_order_printed_pos_a_isBigO`.
3. `hasAllOrdersPoincareExpansion_havelockH_neg_large_order` and
   `havelockH_neg_large_order_sub_imAxis_isBigO`: Theorem 7 Part 2 (Eq. 4.5, dominant
   imaginary-axis series and exponentially small vertical-saddle contribution), together with
   Case-1 erratum disproof `not_havelockH_neg_large_order_printed_k_exp_isBigO`.
-/

public section

noncomputable section

open Real Complex MeasureTheory Filter Topology Set
open scoped Interval BigOperators Nat

namespace Papers.arxiv_2109_00529

/-! ### 3. Section 4: Master Vertical-Saddle Expansion and Theorem 7 -/

private lemma inv_cos_sq_eq_one_add_tan_sq_of_ne_zero {z : ℂ} (hcos : Complex.cos z ≠ 0) :
    (Complex.cos z ^ 2)⁻¹ = 1 + Complex.tan z ^ 2 := by
  rw [Complex.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
    Complex.cos_sq_add_sin_sq, one_div]

private lemma exists_vertical_saddle_phase_rem {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 1 ≤ M) :
    let β : ℝ := saddleBeta a
    let s : ℝ := Real.sqrt (1 + a)
    let r_a : ℝ := Real.sqrt (s / a)
    let ρ : ℝ := a / (2 * (1 + a))
    let Y : ℝ → ℝ := fun w ↦
      β - s⁻¹ * ∑ j ∈ Finset.range (M + 1),
        (coeffSaddleNorm ρ j / ((j : ℝ) + 1)) * (-r_a * w) ^ (j + 1)
    ∃ δ₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ w ∈ Icc (-δ₀) δ₀,
      0 < Y w ∧
        |a * Y w + (Real.tanh (Y w))⁻¹ - saddleOmega a - w ^ 2| ≤ C * |w| ^ (M + 3) := by
  intro β s r_a ρ Y
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 1 + a := Real.sq_sqrt (by linarith)
  have hr_a_sq : r_a ^ 2 = s / a := Real.sq_sqrt (div_nonneg hs_pos.le ha.le)
  have hβ_pos : 0 < β := saddleBeta_pos ha
  let u₀ : ℂ := ((Real.pi / 2 : ℝ) : ℂ) + (β : ℂ) * Complex.I
  let t₀ : ℂ := Complex.tan u₀
  let α : ℂ := -(a : ℂ)
  let σ : ℂ := -Complex.I / (s : ℂ)
  let ζ : ℂ := -(r_a : ℂ)
  have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have h1a_c : ((1 + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have ht₀ : t₀ = (s : ℂ) * Complex.I := by
    dsimp [t₀, u₀]; rw [tan_pi_div_two_add_mul_I hβ_pos.ne', tanh_saddleBeta ha, inv_inv]
  have hα : 1 + t₀ ^ 2 = α := by
    rw [ht₀, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hs_sq]; dsimp [α]; push_cast; ring
  have hσ : t₀ * σ = 1 := by
    rw [ht₀]; dsimp [σ]; rw [mul_div_assoc', div_eq_iff hs_c]
    linear_combination -(s : ℂ) * Complex.I_sq
  have hρ : (ρ : ℂ) = (1 / 2 : ℂ) * α * σ ^ 2 := by
    dsimp [ρ, α, σ]; rw [div_pow, neg_sq, Complex.I_sq, ← Complex.ofReal_pow, hs_sq]
    push_cast; field_simp [h1a_c]
  let U : ℝ → ℂ := fun w ↦ u₀ + σ * coeffSaddlePoly ρ M (ζ * (w : ℂ))
  have hU_eq : ∀ w : ℝ, U w = ((Real.pi / 2 : ℝ) : ℂ) + (Y w : ℂ) * Complex.I := fun w ↦ by
    have hpoly : coeffSaddlePoly ρ M (-(r_a : ℂ) * (w : ℂ)) =
        ((∑ j ∈ Finset.range (M + 1),
          (coeffSaddleNorm ρ j / ((j : ℝ) + 1)) * (-r_a * w) ^ (j + 1) : ℝ) : ℂ) := by
      rw [coeffSaddlePoly_def]; push_cast; rfl
    dsimp only [U, u₀, σ, ζ, Y]; rw [hpoly]; push_cast; ring
  obtain ⟨R₀, hR₀_cont, hR₀_eq⟩ := exists_continuous_coeffSaddleNorm_poly_rem ρ hM
  have hY0 : Y 0 = β := by
    dsimp only [Y]
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [mul_zero, zero_pow (by omega), mul_zero], mul_zero,
      sub_zero]
  have hY_cont : Continuous Y := by dsimp [Y]; fun_prop
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (hY_cont.continuousAt.preimage_mem_nhds (by rw [hY0]; exact Ioi_mem_nhds hβ_pos))
  let δ₁ : ℝ := r₀ / 2
  have hY_pos : ∀ w ∈ Icc (-δ₁) δ₁, 0 < Y w := fun w hw ↦ hr₀_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hw).trans_lt (show δ₁ < r₀ from half_lt_self hr₀_pos)
  have hU_deriv : ∀ w : ℝ, HasDerivAt U (σ * ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ))) w :=
    fun w ↦ (((hasDerivAt_coeffSaddlePoly_comp_mul ρ M ζ w).const_mul σ).const_add u₀).congr_deriv
      (by ring)
  let D : ℂ → ℂ := fun z ↦ coeffSaddlePoly ρ M z + z ^ 2
  let E : ℝ → ℂ := fun w ↦
    Complex.tan (U w) - t₀ - α * (U w - u₀) - α * σ * (ζ * (w : ℂ)) ^ 2
  have hE0 : E 0 = 0 := by simp [E, show U 0 = u₀ by rw [hU_eq 0, hY0], t₀]
  have hE_eq_D : ∀ w : ℝ, Complex.tan (U w) - t₀ = α * σ * D (ζ * (w : ℂ)) + E w := fun w ↦ by
    dsimp only [E, D, U, t₀]; ring
  let R : ℝ → ℂ := fun w ↦ 2 * α * σ * ζ ^ (M + 3) * R₀ (ζ * (w : ℂ))
  let factor : ℝ → ℂ := fun w ↦
    (Complex.tan (U w) + t₀ + α * σ * D (ζ * (w : ℂ))) *
      (σ * ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ)))
  let E' : ℝ → ℂ := fun w ↦ factor w * E w + ((w ^ (M + 2) : ℝ) : ℂ) * R w
  have hE_deriv : ∀ w ∈ Icc (-δ₁) δ₁, HasDerivAt E (E' w) w := fun w hw ↦ by
    have hcos_ne : Complex.cos (U w) ≠ 0 := by
      rw [hU_eq w]; exact cos_add_mul_I_ne_zero_of_im_ne_zero (Real.pi / 2) (hY_pos w hw).ne'
    have htan_w : HasDerivAt (fun s : ℝ ↦ Complex.tan (U s))
        ((1 + Complex.tan (U w) ^ 2) * (σ * ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ)))) w := by
      have h1 := Complex.hasDerivAt_tan hcos_ne
      rw [one_div, inv_cos_sq_eq_one_add_tan_sq_of_ne_zero hcos_ne] at h1
      simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm] using
        (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w (hU_deriv w)
    have hpow2 : HasDerivAt (fun s : ℝ ↦ α * σ * (ζ * (s : ℂ)) ^ 2)
        (2 * α * σ * ζ * (ζ * (w : ℂ))) w := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ζ * (s : ℂ)) ζ w := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul ζ
      exact ((hlin.pow 2).const_mul (α * σ)).congr_deriv (by ring)
    refine (((htan_w.sub_const t₀).sub (((hU_deriv w).sub_const u₀).const_mul α)).sub
      hpow2).congr_deriv ?_
    dsimp only [E', factor, R]
    have hDw := hE_eq_D w
    have hR₀w : (D (ζ * (w : ℂ)) + (ρ : ℂ) * D (ζ * (w : ℂ)) ^ 2) *
        coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ)) - ζ * (w : ℂ) =
        (ζ * (w : ℂ)) ^ (M + 2) * R₀ (ζ * (w : ℂ)) := hR₀_eq (ζ * (w : ℂ))
    have hpow_z : 2 * α * σ * ζ * ((ζ * (w : ℂ)) ^ (M + 2) * R₀ (ζ * (w : ℂ))) =
        ((w ^ (M + 2) : ℝ) : ℂ) * (2 * α * σ * ζ ^ (M + 3) * R₀ (ζ * (w : ℂ))) := by
      rw [mul_pow, Complex.ofReal_pow, pow_succ' ζ (M + 2)]; ring
    rw [← hpow_z, ← hR₀w]
    generalize D (ζ * (w : ℂ)) = Dw at hDw ⊢
    generalize E w = Ew at hDw ⊢
    generalize Complex.tan (U w) = Tw at hDw ⊢
    generalize coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ)) = V'w at ⊢
    linear_combination (σ * ζ * V'w) * hα + (2 * α * σ * Dw * ζ * V'w) * hσ -
      (2 * α * σ * Dw ^ 2 * ζ * V'w) * hρ + ((Tw + t₀ + α * σ * Dw) * (σ * ζ * V'w)) * hDw
  have hfactor_contOn : ContinuousOn factor (Icc (-δ₁) δ₁) := by
    have hU_cont : Continuous U := by rw [show U = fun w ↦ ((Real.pi / 2 : ℝ) : ℂ) +
      (Y w : ℂ) * Complex.I from funext hU_eq]; fun_prop
    have htan_cont : ContinuousOn (fun w : ℝ ↦ Complex.tan (U w)) (Icc (-δ₁) δ₁) := fun w hw ↦ by
      have hcos : Complex.cos (U w) ≠ 0 := by
        rw [hU_eq w]; exact cos_add_mul_I_ne_zero_of_im_ne_zero (Real.pi / 2) (hY_pos w hw).ne'
      exact ((Complex.hasDerivAt_tan hcos).continuousAt.comp
        hU_cont.continuousAt).continuousWithinAt
    have hlin_c : Continuous (fun w : ℝ ↦ ζ * (w : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    exact ((htan_cont.add continuousOn_const).add (continuous_const.mul
      (((continuous_coeffSaddlePoly ρ M).comp hlin_c).add (hlin_c.pow 2))).continuousOn).mul
      (continuous_const.mul ((continuous_coeffSaddlePolyDeriv ρ M).comp hlin_c)).continuousOn
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hfactor_contOn
  have hR_cont : Continuous R :=
    continuous_const.mul (hR₀_cont.comp (continuous_const.mul Complex.continuous_ofReal))
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-δ₁) δ₁)
    hR_cont.continuousOn
  let L : ℝ := max L₀ 0
  let C₁ : ℝ := max C₀ 0
  have hbound : ∀ w ∈ Icc (-δ₁) δ₁, ‖E' w‖ ≤ L * ‖E w‖ + C₁ * |w| ^ (M + 2) := fun w hw ↦ by
    have h1 : ‖E' w‖ ≤ ‖factor w‖ * ‖E w‖ + |w| ^ (M + 2) * ‖R w‖ := by
      dsimp only [E']
      calc ‖factor w * E w + ((w ^ (M + 2) : ℝ) : ℂ) * R w‖
          ≤ ‖factor w * E w‖ + ‖((w ^ (M + 2) : ℝ) : ℂ) * R w‖ := norm_add_le _ _
        _ = ‖factor w‖ * ‖E w‖ + |w| ^ (M + 2) * ‖R w‖ := by
          rw [norm_mul (factor w), norm_mul (((w ^ (M + 2) : ℝ) : ℂ)),
            Complex.norm_real, Real.norm_eq_abs (w ^ (M + 2)), abs_pow]
    linarith [h1,
      mul_le_mul_of_nonneg_right ((hL₀ w hw).trans (le_max_left L₀ 0)) (norm_nonneg (E w)),
      mul_le_mul_of_nonneg_left ((hC₀ w hw).trans (le_max_left C₀ 0))
        (by positivity : 0 ≤ |w| ^ (M + 2))]
  let δ₀ : ℝ := min δ₁ (1 / (2 * (L + 1)))
  refine ⟨δ₀, lt_min (half_pos hr₀_pos) (div_pos one_pos (by positivity)), 2 * C₁, by positivity,
    fun w hw ↦ ?_⟩
  have hw_abs : |w| ≤ δ₀ := abs_le.mpr hw
  have hYw_pos : 0 < Y w := hY_pos w (abs_le.mp (hw_abs.trans (min_le_left _ _)))
  refine ⟨hYw_pos, ?_⟩
  have hnormE := norm_le_of_deriv_le_linear (le_max_right L₀ 0) (le_max_right C₀ 0) hE0 hE_deriv
    hbound hw_abs
  have hE_eq_real :
      E w = ((a * Y w + (Real.tanh (Y w))⁻¹ - saddleOmega a - w ^ 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [E]
    have hdiff_u : ((Real.pi / 2 : ℝ) : ℂ) + (Y w : ℂ) * Complex.I - u₀ =
        ((Y w - β : ℝ) : ℂ) * Complex.I := by dsimp [u₀]; push_cast; ring
    have hquad : α * σ * (ζ * (w : ℂ)) ^ 2 = ((w ^ 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [α, σ, ζ]; rw [mul_pow, neg_sq, ← Complex.ofReal_pow, hr_a_sq, Complex.ofReal_div]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne', hs_c]
    rw [hU_eq w, tan_pi_div_two_add_mul_I hYw_pos.ne', ht₀, hdiff_u, hquad, saddleOmega_def]
    dsimp [α, β, s]; rw [saddleBeta_def]; push_cast; ring
  rwa [hE_eq_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hnormE

private lemma hasDerivAt_vertical_phase (a : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ a * t + (Real.tanh t)⁻¹) (a - (Real.sinh y ^ 2)⁻¹) y := by
  have hsinh : Real.sinh y ≠ 0 := Real.sinh_ne_zero.mpr hy.ne'
  have hcosh : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have htanh : Real.tanh y ≠ 0 := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero hsinh hcosh
  have hd1 : HasDerivAt (fun t : ℝ ↦ a * t) a y := by simpa using (hasDerivAt_id y).const_mul a
  have hd2 : HasDerivAt (fun t : ℝ ↦ (Real.tanh t)⁻¹) (-(Real.sinh y ^ 2)⁻¹) y := by
    refine ((hasDerivAt_tanh_one_sub_sq y).inv htanh).congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
    field_simp [hsinh, hcosh]; linear_combination -hch
  simpa only [sub_eq_add_neg] using hd1.fun_add hd2

private lemma sinh_saddleBeta_sq {a : ℝ} (ha : 0 < a) : Real.sinh (saddleBeta a) ^ 2 = a⁻¹ := by
  have ht := tanh_saddleBeta ha
  rw [Real.tanh_eq_sinh_div_cosh] at ht
  have hsq : Real.sinh (saddleBeta a) ^ 2 / Real.cosh (saddleBeta a) ^ 2 = (1 + a)⁻¹ := by
    rw [← div_pow, ht, inv_pow, Real.sq_sqrt (by linarith)]
  have hch : Real.cosh (saddleBeta a) ^ 2 = 1 + Real.sinh (saddleBeta a) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (saddleBeta a)]
  rw [hch, div_eq_iff (by positivity : (1 : ℝ) + Real.sinh (saddleBeta a) ^ 2 ≠ 0)] at hsq
  have hmul := congrArg (fun t ↦ t * (1 + a)) hsq
  field_simp [show (1 + a : ℝ) ≠ 0 by linarith, ha.ne'] at hmul ⊢
  linarith only [hmul]

private lemma phi_vertical_ge_of_le_saddleBeta {a y₁ y₂ : ℝ} (ha : 0 < a)
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) (hy₂ : y₂ ≤ saddleBeta a) :
    a * y₂ + (Real.tanh y₂)⁻¹ ≤ a * y₁ + (Real.tanh y₁)⁻¹ := by
  refine (antitoneOn_of_deriv_nonpos (convex_Icc y₁ y₂)
    (fun y hm ↦ (hasDerivAt_vertical_phase a (hy₁.trans_le hm.1)).continuousAt.continuousWithinAt)
    (fun y hm ↦ (hasDerivAt_vertical_phase a
      (hy₁.trans_le (interior_subset hm).1)).differentiableAt.differentiableWithinAt)
    fun y hm ↦ ?_) ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  have hy_Icc := interior_subset hm
  have hy_pos : 0 < y := hy₁.trans_le hy_Icc.1
  rw [(hasDerivAt_vertical_phase a hy_pos).deriv]
  have hsq_le : Real.sinh y ^ 2 ≤ a⁻¹ := by
    rw [← sinh_saddleBeta_sq ha]
    exact pow_le_pow_left₀ (Real.sinh_pos_iff.mpr hy_pos).le
      (Real.sinh_le_sinh.mpr (hy_Icc.2.trans hy₂)) 2
  linarith [inv_anti₀ (sq_pos_of_pos (Real.sinh_pos_iff.mpr hy_pos)) hsq_le, inv_inv a]

private lemma phi_vertical_ge_of_ge_saddleBeta {a y₁ y₂ : ℝ} (ha : 0 < a)
    (hy₁ : saddleBeta a ≤ y₁) (hy : y₁ ≤ y₂) :
    a * y₁ + (Real.tanh y₁)⁻¹ ≤ a * y₂ + (Real.tanh y₂)⁻¹ := by
  have hβ_pos : 0 < saddleBeta a := saddleBeta_pos ha
  refine (monotoneOn_of_deriv_nonneg (convex_Icc y₁ y₂)
    (fun y hm ↦ (hasDerivAt_vertical_phase a
      (hβ_pos.trans_le (hy₁.trans hm.1))).continuousAt.continuousWithinAt)
    (fun y hm ↦ (hasDerivAt_vertical_phase a
      (hβ_pos.trans_le (hy₁.trans (interior_subset hm).1))).differentiableAt.differentiableWithinAt)
    fun y hm ↦ ?_) ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  have hy_Icc := interior_subset hm
  rw [(hasDerivAt_vertical_phase a (hβ_pos.trans_le (hy₁.trans hy_Icc.1))).deriv]
  have hsq_ge : a⁻¹ ≤ Real.sinh y ^ 2 := by
    rw [← sinh_saddleBeta_sq ha]
    exact pow_le_pow_left₀ (Real.sinh_pos_iff.mpr hβ_pos).le
      (Real.sinh_le_sinh.mpr (hy₁.trans hy_Icc.1)) 2
  linarith [inv_anti₀ (inv_pos.mpr ha) hsq_ge, inv_inv a]

private lemma two_div_pi_mul_sqrt_pi_div_sqrt {a : ℝ} (ha : 0 < a) :
    (2 / Real.pi) * (Real.sqrt Real.pi / Real.sqrt (a * Real.sqrt (1 + a))) =
      2 / Real.sqrt (Real.pi * a * Real.sqrt (1 + a)) := by
  rw [mul_assoc, Real.sqrt_mul Real.pi_pos.le]
  have hpi_sq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have has_sq : Real.sqrt (a * Real.sqrt (1 + a)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos ha (Real.sqrt_pos.mpr (by linarith)))).ne'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero Real.pi_pos.ne' has_sq)
    (mul_ne_zero hpi_sq has_sq)]
  linear_combination 2 * Real.sqrt (a * Real.sqrt (1 + a)) * Real.sq_sqrt Real.pi_pos.le

private lemma top_integral_exp_batemanPsiNeg_isBigO {a R B : ℝ} (hR : 0 < R) (haR : B ≤ a * R) :
    (fun x : ℝ ↦
      ((2 / Real.pi : ℝ) : ℂ) *
        ∫ ξ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))) =O[atTop]
      (fun x : ℝ ↦ Real.exp (-B * x)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_⟩
  rw [one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg zero_le_two Real.pi_pos.le),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi / 2)
    (C := Real.exp (-B * x))
    (f := fun ξ : ℝ ↦ Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I)))
    fun ξ _ ↦ (norm_exp_batemanPsiNeg_le_exp_neg_mul hx hR).trans
      (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left haR hx.le]))
  rw [sub_zero, abs_of_pos (half_pos Real.pi_pos)] at hint
  calc (2 / Real.pi) *
          ‖∫ ξ in (0 : ℝ)..(Real.pi / 2),
            Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))‖
      ≤ (2 / Real.pi) * (Real.exp (-B * x) * (Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left hint (div_nonneg zero_le_two Real.pi_pos.le)
    _ = Real.exp (-B * x) := by field_simp [Real.pi_pos.ne']

/-- **Master Vertical-Saddle All-Orders Poincaré Expansion** (Section 4, Eqs. 4.1–4.2,
``, ``): for any $a > 0$ and any $R > \beta(a)$,
$\mathrm{e}^{x\Omega(a)} \int_0^R \mathrm{e}^{-x(a y + \coth y)}\,\mathrm{d}y$ has the all-orders
Poincaré asymptotic expansion along $x^{-(2k+1)/2}$ with coefficients
$k \mapsto \frac{\sqrt{\pi}}{\sqrt{a\sqrt{1+a}}} \left(\frac{1}{2}\right)_k \hat{A}_{2k}(-a)$. -/
theorem hasAllOrdersPoincareExpansion_vertical_saddle {a R : ℝ} (ha : 0 < a)
    (hR : saddleBeta a < R) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)))
      (fun x : ℝ ↦
        Real.exp (x * saddleOmega a) *
          ∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹))))
      (fun k : ℕ ↦
        (Real.sqrt Real.pi / Real.sqrt (a * Real.sqrt (1 + a))) *
          pochhammerReal (1 / 2) k * coeffAhatEven (-a) k) := by
  have hpos_N : ∀ N : ℕ, 1 ≤ N →
      Asymptotics.HasPoincareExpansion atTop
        (fun k (x : ℝ) ↦ x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)))
        (fun x : ℝ ↦
          Real.exp (x * saddleOmega a) *
            ∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹))))
        (fun k : ℕ ↦
          (Real.sqrt Real.pi / Real.sqrt (a * Real.sqrt (1 + a))) *
            pochhammerReal (1 / 2) k * coeffAhatEven (-a) k) N := by
    intro N hN
    rw [Asymptotics.hasPoincareExpansion_iff]
    let M : ℕ := 2 * N
    let β : ℝ := saddleBeta a
    let s : ℝ := Real.sqrt (1 + a)
    let r_a : ℝ := Real.sqrt (s / a)
    let lam_a : ℝ := 1 / Real.sqrt (a * s)
    let ρ : ℝ := a / (2 * (1 + a))
    have hβ_pos : 0 < β := saddleBeta_pos ha
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hr_a_sq : r_a ^ 2 = s / a := Real.sq_sqrt (div_nonneg hs_pos.le ha.le)
    have hlam_a_pos : 0 < lam_a := div_pos one_pos (Real.sqrt_pos.mpr (mul_pos ha hs_pos))
    have hlam_eq : r_a / s = lam_a := by
      dsimp [r_a, lam_a]
      rw [Real.sqrt_div hs_pos.le, div_div,
        show Real.sqrt s / (Real.sqrt a * s) = 1 / (Real.sqrt a * Real.sqrt s) by
          rw [div_eq_div_iff (mul_ne_zero (Real.sqrt_pos.mpr ha).ne' hs_pos.ne')
            (mul_ne_zero (Real.sqrt_pos.mpr ha).ne' (Real.sqrt_pos.mpr hs_pos).ne')]
          linear_combination Real.sqrt a * Real.sq_sqrt hs_pos.le,
        ← Real.sqrt_mul ha.le]
    let Y : ℝ → ℝ := fun w ↦
      β - s⁻¹ * ∑ j ∈ Finset.range (M + 1),
        (coeffSaddleNorm ρ j / ((j : ℝ) + 1)) * (-r_a * w) ^ (j + 1)
    let Y' : ℝ → ℝ := fun w ↦
      lam_a * ∑ j ∈ Finset.range (M + 1), coeffSaddleNorm ρ j * (-r_a * w) ^ j
    obtain ⟨δ₀, hδ₀_pos, C, hC_nn, hrem⟩ := exists_vertical_saddle_phase_rem ha (M := M) (by omega)
    have hY0 : Y 0 = β := by
      dsimp only [Y]
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [mul_zero, zero_pow (by omega), mul_zero], mul_zero,
        sub_zero]
    have hY'0 : Y' 0 = lam_a := by dsimp only [Y']; rw [Finset.sum_range_succ']; simp
    have hY_cont : Continuous Y := by dsimp [Y]; fun_prop
    have hY'_cont : Continuous Y' := by dsimp [Y']; fun_prop
    have hY_deriv : ∀ w : ℝ, HasDerivAt Y (Y' w) w := fun w ↦ by
      dsimp only [Y, Y']
      have hlin : HasDerivAt (fun t : ℝ ↦ -r_a * t) (-r_a) w := by
        simpa using (hasDerivAt_id w).const_mul (-r_a)
      have hsum := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range (M + 1)) ↦
        (hlin.pow (j + 1)).const_mul (coeffSaddleNorm ρ j / ((j : ℝ) + 1))
      refine ((hsum.const_mul s⁻¹).const_sub β).congr_deriv ?_
      rw [← hlam_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_sub_cancel]; push_cast
      field_simp [hs_pos.ne', show (j : ℝ) + 1 ≠ 0 by positivity]
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp
      (hY_cont.continuousAt.preimage_mem_nhds (by rw [hY0]; exact Ioo_mem_nhds hβ_pos hR))
    obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp
      (hY'_cont.continuousAt.preimage_mem_nhds (by rw [hY'0]; exact Ioi_mem_nhds hlam_a_pos))
    let δ : ℝ := min (min δ₀ (δ₁ / 2)) (min (δ₂ / 2) (min 1 (1 / (2 * (|C| + 1)))))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos (half_pos hδ₁_pos))
      (lt_min (half_pos hδ₂_pos) (lt_min zero_lt_one (div_pos one_pos (by positivity))))
    have hδ_le_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_one : δ ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hδ_le_C : δ ≤ 1 / (2 * (|C| + 1)) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hY_Ioo : ∀ w ∈ Icc (-δ) δ, Y w ∈ Ioo 0 R := fun w hw ↦ hδ₁_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.mpr hw).trans_lt
        (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₁_pos))
    have hY'_pos : ∀ w ∈ Icc (-δ) δ, 0 < Y' w := fun w hw ↦ hδ₂_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.mpr hw).trans_lt
        (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₂_pos))
    have hY_strictMono : StrictMonoOn Y (Icc (-δ) δ) :=
      strictMonoOn_of_deriv_pos (convex_Icc (-δ) δ) hY_cont.continuousOn fun w hw ↦ by
        rw [(hY_deriv w).deriv]; exact hY'_pos w (interior_subset hw)
    have hY_neg_lt_β : Y (-δ) < β := by
      rw [← hY0]; exact hY_strictMono ⟨le_rfl, by linarith⟩ ⟨by linarith, hδ_pos.le⟩ (by linarith)
    have hβ_lt_Y_pos : β < Y δ := by
      rw [← hY0]; exact hY_strictMono ⟨by linarith, hδ_pos.le⟩ ⟨by linarith, le_rfl⟩ hδ_pos
    have hY_neg_pos : 0 < Y (-δ) := (hY_Ioo (-δ) ⟨le_rfl, by linarith⟩).1
    have hY_pos_lt_R : Y δ < R := (hY_Ioo δ ⟨by linarith, le_rfl⟩).2
    let B : ℝ := (1 / 2 : ℝ) * δ ^ 2
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hphi_bd : ∀ w : ℝ, |w| = δ → B ≤ a * Y w + (Real.tanh (Y w))⁻¹ - saddleOmega a := by
      intro w hw
      have h1 : |a * Y w + (Real.tanh (Y w))⁻¹ - saddleOmega a - w ^ 2| ≤ C * |w| ^ (M + 3) :=
        (hrem w (abs_le.mp (hw.le.trans hδ_le_δ₀))).2
      have hsq : w ^ 2 = δ ^ 2 := by rw [← sq_abs w, hw]
      rw [hw, hsq] at h1
      have h2 := (abs_le.mp (h1.trans (mul_pow_le_half_pow (p := 2) (M := M + 3) (by omega)
        hδ_le_one hδ_le_C hδ_pos.le le_rfl))).1
      dsimp [B]; linarith only [h2]
    let γN : ℝ := ((2 * N + 1 : ℕ) : ℝ) / 2
    have htail_bnd : ∀ {u v : ℝ}, u ≤ v →
        (∀ y ∈ Ioc u v, saddleOmega a + B ≤ a * y + (Real.tanh y)⁻¹) →
        (fun x : ℝ ↦ Real.exp (x * saddleOmega a) *
          ∫ y in u..v, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γN)) := fun {u v} huv hge ↦ by
      refine (Asymptotics.isBigO_iff.mpr ⟨v - u, (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_⟩
        : _ =O[atTop] fun x : ℝ ↦ Real.exp (-B * x)).trans (isBigO_exp_neg_mul_rpow_neg hB_pos γN)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
        (C := Real.exp (-(x * (saddleOmega a + B))))
        (f := fun y : ℝ ↦ Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) fun y hy ↦ by
          rw [Set.uIoc_of_le huv] at hy
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
          linarith [mul_le_mul_of_nonneg_left (hge y hy) hx.le]
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hle
      calc Real.exp (x * saddleOmega a) *
              |∫ y in u..v, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))|
          ≤ Real.exp (x * saddleOmega a) * (Real.exp (-(x * (saddleOmega a + B))) * (v - u)) :=
            mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = (v - u) * (Real.exp (x * saddleOmega a) * Real.exp (-(x * (saddleOmega a + B)))) := by
            ring
        _ = (v - u) * Real.exp (-B * x) := by rw [← Real.exp_add]; congr 2; ring
    have htail_left := htail_bnd hY_neg_pos.le fun y hy ↦ by
      linarith [phi_vertical_ge_of_le_saddleBeta ha hy.1 hy.2 hY_neg_lt_β.le,
        hphi_bd (-δ) (by rw [abs_neg, abs_of_pos hδ_pos])]
    have htail_right := htail_bnd hY_pos_lt_R.le fun y hy ↦ by
      linarith [phi_vertical_ge_of_ge_saddleBeta ha hβ_lt_Y_pos.le hy.1.le,
        hphi_bd δ (abs_of_pos hδ_pos)]
    let Ψ : ℝ → ℂ := fun w ↦ -(((a * Y w + (Real.tanh (Y w))⁻¹ - saddleOmega a : ℝ) : ℂ))
    have hside : ∀ sgn : ℝ, |sgn| = 1 →
        (fun x : ℝ ↦
          (∫ w in (0 : ℝ)..δ, Complex.exp ((x : ℂ) * Ψ (sgn * w)) * (Y' (sgn * w) : ℂ)) -
            ∫ w in (0 : ℝ)..δ, ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) * (Y' (sgn * w) : ℂ))
        =O[atTop] (fun x : ℝ ↦ x ^ (-γN)) := fun sgn hsgn ↦ by
      have hYs : Continuous (fun w : ℝ ↦ Y (sgn * w)) :=
        hY_cont.comp (continuous_const.mul continuous_id)
      have hY's : Continuous (fun w : ℝ ↦ (Y' (sgn * w) : ℂ)) :=
        Complex.continuous_ofReal.comp (hY'_cont.comp (continuous_const.mul continuous_id))
      have hΨs_cont : ContinuousOn (fun w : ℝ ↦ Ψ (sgn * w)) (Icc 0 δ) := by
        refine (Complex.continuous_ofReal.comp_continuousOn
          (((continuousOn_const.mul hYs.continuousOn).add ?_).sub continuousOn_const)).neg
        refine (Real.continuous_tanh.comp hYs).continuousOn.inv₀ fun w hw ↦ ?_
        dsimp only [Function.comp_apply]
        have hmem : sgn * w ∈ Icc (-δ) δ := abs_le.mp (by
          rw [abs_mul, hsgn, one_mul, abs_of_nonneg hw.1]; exact hw.2)
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_ne_zero (Real.sinh_ne_zero.mpr (hY_Ioo _ hmem).1.ne') (Real.cosh_pos _).ne'
      have hΨs_rem : ∀ w ∈ Icc 0 δ, ‖Ψ (sgn * w) + (w ^ 2 : ℂ)‖ ≤ C * w ^ (M + 3) := fun w hw ↦ by
        have habs : |sgn * w| = w := by rw [abs_mul, hsgn, one_mul, abs_of_nonneg hw.1]
        have h1 := (hrem (sgn * w) (abs_le.mp (habs.le.trans (hw.2.trans hδ_le_δ₀)))).2
        rw [habs, ← sq_abs (sgn * w), habs] at h1
        rw [show Ψ (sgn * w) + (w ^ 2 : ℂ) =
            -((a * Y (sgn * w) + (Real.tanh (Y (sgn * w)))⁻¹ - saddleOmega a - w ^ 2 : ℝ) : ℂ) by
          dsimp [Ψ]; push_cast; ring, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact h1
      have hrep := intervalIntegral_exp_phase_sub_exp_neg_pow_isBigO (p := 2) (M := M + 3) (γ := γN)
        (by norm_num : 0 < 2) hδ_pos (by dsimp [γN, M]; push_cast; linarith)
        hΨs_cont hY's.continuousOn hΨs_rem
        (fun w hw ↦ mul_pow_le_half_pow (p := 2) (M := M + 3) (by omega)
          hδ_le_one hδ_le_C hw.1 hw.2)
      refine hrep.congr_left fun x ↦ ?_
      have hi1 : IntervalIntegrable
          (fun w ↦ Complex.exp ((x : ℂ) * Ψ (sgn * w)) * (Y' (sgn * w) : ℂ)) volume 0 δ :=
        ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hΨs_cont)).mul
          hY's.continuousOn).intervalIntegrable_of_Icc hδ_pos.le
      have hi2 : IntervalIntegrable
          (fun w ↦ ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) * (Y' (sgn * w) : ℂ)) volume 0 δ :=
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_pow 2)).neg)).mul hY's).intervalIntegrable 0 δ
      simpa only [sub_mul] using intervalIntegral.integral_sub hi1 hi2
    have hY'_even : ∀ w : ℝ,
        ((Y' (1 * w) : ℝ) : ℂ) + ((Y' ((-1) * w) : ℝ) : ℂ) =
          ∑ k ∈ Finset.range (N + 1),
            ((2 * lam_a * coeffAhatEven (-a) k : ℝ) : ℂ) * (w : ℂ) ^ (0 + 2 * k) := fun w ↦ by
      simp only [one_mul, neg_one_mul]; dsimp only [Y']
      have h1 :
          (((lam_a * ∑ j ∈ Finset.range (M + 1), coeffSaddleNorm ρ j * (-r_a * w) ^ j : ℝ) : ℂ) +
            ((lam_a * ∑ j ∈ Finset.range (M + 1),
              coeffSaddleNorm ρ j * (-r_a * (-w)) ^ j : ℝ) : ℂ)) =
          (lam_a : ℂ) * ((∑ j ∈ Finset.range (2 * N + 1),
              ((coeffSaddleNorm ρ j * (-r_a) ^ j : ℝ) : ℂ) * (w : ℂ) ^ j) +
            (∑ j ∈ Finset.range (2 * N + 1),
              ((coeffSaddleNorm ρ j * (-r_a) ^ j : ℝ) : ℂ) * (-(w : ℂ)) ^ j)) := by
        dsimp only [M]; push_cast; rw [← mul_add]; congr 1
        congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
        · rw [mul_pow]; ring
        · rw [mul_pow]; ring
      rw [h1, sum_range_even_add_neg N (fun j ↦ ((coeffSaddleNorm ρ j * (-r_a) ^ j : ℝ) : ℂ)) w,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [zero_add, coeffAhatEven_def, show -(-a) / (2 * (1 - -a)) = ρ by dsimp [ρ]; ring,
        show (-1 : ℝ) ^ k * (Real.sqrt (1 - -a) / -a) ^ k = (-r_a) ^ (2 * k) by
          rw [pow_mul, neg_sq, hr_a_sq, show 1 - -a = 1 + a by ring, ← mul_pow]; dsimp [s]
          congr 1; ring]
      push_cast; ring
    have hgauss :
        (fun x : ℝ ↦
          (∫ w in (0 : ℝ)..δ, ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
              ∑ k ∈ Finset.range (N + 1),
                ((2 * lam_a * coeffAhatEven (-a) k : ℝ) : ℂ) * (w : ℂ) ^ (0 + 2 * k)) -
            ∑ k ∈ Finset.range N, (x ^ (-(((1 + 0 + 2 * k : ℕ) : ℝ) / 2))) •
              ((((1 / 2 : ℝ) * Real.Gamma (((1 + 0 + 2 * k : ℕ) : ℝ) / 2)) : ℝ) •
                ((2 * lam_a * coeffAhatEven (-a) k : ℝ) : ℂ))) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γN)) :=
      (intervalIntegral_exp_neg_mul_sq_sum_sub_isBigO 0 N hδ_pos
        (fun k ↦ ((2 * lam_a * coeffAhatEven (-a) k : ℝ) : ℂ))).congr_right fun x ↦ by
        congr 2; dsimp only [γN]; push_cast; ring
    have hmid_c :
        (fun x : ℝ ↦
          ((Real.exp (x * saddleOmega a) *
              ∫ y in (Y (-δ))..(Y δ), Real.exp (-(x * (a * y + (Real.tanh y)⁻¹))) : ℝ) : ℂ) -
            ∑ k ∈ Finset.range N,
              (((Real.sqrt Real.pi / Real.sqrt (a * Real.sqrt (1 + a))) *
                pochhammerReal (1 / 2) k * coeffAhatEven (-a) k *
                x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ)) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γN)) := by
      refine (((hside 1 (abs_one)).add (hside (-1) (by simp))).add hgauss).congr_left fun x ↦ ?_
      have hcomp : (∫ y in (Y (-δ))..(Y δ), Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) =
          ∫ w in (-δ)..δ, Real.exp (-(x * (a * Y w + (Real.tanh (Y w))⁻¹))) * Y' w := by
        have h := intervalIntegral.integral_comp_mul_deriv' (a := -δ) (b := δ)
          (g := fun y ↦ Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) (f := Y) (f' := Y')
          (fun w _ ↦ hY_deriv w) hY'_cont.continuousOn ?_
        · rw [← h]
          exact intervalIntegral.integral_congr fun w _ ↦ rfl
        · refine Real.continuous_exp.comp_continuousOn
            ((continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).add ?_)).neg)
          refine Real.continuous_tanh.continuousOn.inv₀ fun y hy ↦ ?_
          obtain ⟨w, hw, rfl⟩ := hy
          rw [Set.uIcc_of_le (by linarith : -δ ≤ δ)] at hw
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_ne_zero (Real.sinh_ne_zero.mpr (hY_Ioo w hw).1.ne') (Real.cosh_pos _).ne'
      have hsplit0 : (∫ w in (-δ)..δ, Real.exp (-(x * (a * Y w + (Real.tanh (Y w))⁻¹))) * Y' w) =
          (∫ w in (0 : ℝ)..δ, Real.exp (-(x * (a * Y (-w) + (Real.tanh (Y (-w)))⁻¹))) * Y' (-w)) +
          (∫ w in (0 : ℝ)..δ, Real.exp (-(x * (a * Y w + (Real.tanh (Y w))⁻¹))) * Y' w) := by
        have hint_all : ContinuousOn
            (fun w : ℝ ↦ Real.exp (-(x * (a * Y w + (Real.tanh (Y w))⁻¹))) * Y' w)
            (Icc (-δ) δ) := by
          refine (Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul
            ((continuousOn_const.mul hY_cont.continuousOn).add ?_)).neg)).mul hY'_cont.continuousOn
          refine (Real.continuous_tanh.comp hY_cont).continuousOn.inv₀ fun w hw ↦ ?_
          dsimp only [Function.comp_apply]; rw [Real.tanh_eq_sinh_div_cosh]
          exact div_ne_zero (Real.sinh_ne_zero.mpr (hY_Ioo w hw).1.ne') (Real.cosh_pos _).ne'
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hint_all.mono (Icc_subset_Icc_right hδ_pos.le)).intervalIntegrable_of_Icc (by linarith))
          ((hint_all.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hδ_pos.le)]
        congr 1
        have hneg := intervalIntegral.integral_comp_neg
          (fun w : ℝ ↦ Real.exp (-(x * (a * Y w + (Real.tanh (Y w))⁻¹))) * Y' w)
          (a := (0 : ℝ)) (b := δ)
        rw [neg_zero] at hneg; exact hneg.symm
      have hmid_eq :
          ((Real.exp (x * saddleOmega a) *
            ∫ y in (Y (-δ))..(Y δ), Real.exp (-(x * (a * y + (Real.tanh y)⁻¹))) : ℝ) : ℂ) =
          (∫ w in (0 : ℝ)..δ, Complex.exp ((x : ℂ) * Ψ (1 * w)) * (Y' (1 * w) : ℂ)) +
          (∫ w in (0 : ℝ)..δ, Complex.exp ((x : ℂ) * Ψ ((-1) * w)) * (Y' ((-1) * w) : ℂ)) := by
        rw [hcomp, hsplit0, mul_add, Complex.ofReal_add, add_comm]
        congr 1 <;>
        · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
          refine intervalIntegral.integral_congr fun w _ ↦ ?_
          simp only [one_mul, neg_one_mul]; dsimp only [Ψ]
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp,
            ← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
      have hadd_g :
          (∫ w in (0 : ℝ)..δ, ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) *
              ∑ k ∈ Finset.range (N + 1),
                ((2 * lam_a * coeffAhatEven (-a) k : ℝ) : ℂ) * (w : ℂ) ^ (0 + 2 * k)) =
          (∫ w in (0 : ℝ)..δ, ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) * (Y' (1 * w) : ℂ)) +
            ∫ w in (0 : ℝ)..δ, ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) * (Y' ((-1) * w) : ℂ) := by
        have hgi : ∀ sgn : ℝ, IntervalIntegrable
            (fun w ↦ ((Real.exp (-(x * w ^ 2)) : ℝ) : ℂ) * (Y' (sgn * w) : ℂ)) volume 0 δ :=
          fun sgn ↦ ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_pow 2)).neg)).mul (Complex.continuous_ofReal.comp
            (hY'_cont.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 δ
        rw [← intervalIntegral.integral_add (hgi 1) (hgi (-1))]
        exact intervalIntegral.integral_congr fun w _ ↦ by rw [← mul_add, hY'_even w]
      have hsum_eq :
          (∑ k ∈ Finset.range N, (x ^ (-(((1 + 0 + 2 * k : ℕ) : ℝ) / 2))) •
              ((((1 / 2 : ℝ) * Real.Gamma (((1 + 0 + 2 * k : ℕ) : ℝ) / 2)) : ℝ) •
                ((2 * lam_a * coeffAhatEven (-a) k : ℝ) : ℂ))) =
          ∑ k ∈ Finset.range N,
            (((Real.sqrt Real.pi / Real.sqrt (a * Real.sqrt (1 + a))) *
              pochhammerReal (1 / 2) k * coeffAhatEven (-a) k *
              x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp : (((1 + 0 + 2 * k : ℕ) : ℝ) / 2) = (((2 * k + 1 : ℕ) : ℝ) / 2) := by
          push_cast; ring
        rw [hexp, show Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 2) =
            Real.sqrt Real.pi * pochhammerReal (1 / 2) k by
          rw [show (((2 * k + 1 : ℕ) : ℝ) / 2) = (k : ℝ) + 1 / 2 by push_cast; ring,
            gamma_add_half_eq_sqrt_pi_mul_pochhammerReal k],
          Complex.real_smul, Complex.real_smul]
        dsimp only [lam_a, s]; push_cast; ring
      rw [hmid_eq, hadd_g, hsum_eq]; ring
    have hmid_r :
        (fun x : ℝ ↦
          Real.exp (x * saddleOmega a) *
              (∫ y in (Y (-δ))..(Y δ), Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) -
            ∑ k ∈ Finset.range N, x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) •
              ((Real.sqrt Real.pi / Real.sqrt (a * Real.sqrt (1 + a))) *
                pochhammerReal (1 / 2) k * coeffAhatEven (-a) k)) =O[atTop]
          (fun x : ℝ ↦ x ^ (-γN)) := by
      refine ((Complex.reCLM.isBigO_comp _ _).trans hmid_c).congr_left fun x ↦ ?_
      dsimp only [Function.comp_apply, Complex.reCLM_apply]
      rw [Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Complex.ofReal_re, smul_eq_mul]; ring
    refine ((htail_left.add hmid_r).add htail_right).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) EventuallyEq.rfl
    dsimp only
    have hint_all := intervalIntegrable_exp_neg_coth ha.le hx (hβ_pos.trans hR).le
    have h1 := hint_all.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le (hβ_pos.trans hR).le]; exact ⟨hY_neg_pos.le, (hY_neg_lt_β.trans hR).le⟩))
    have h2 := hint_all.mono_set (by
      rw [Set.uIcc_of_le (hY_neg_lt_β.trans hβ_lt_Y_pos).le, Set.uIcc_of_le (hβ_pos.trans hR).le]
      exact Icc_subset_Icc hY_neg_pos.le hY_pos_lt_R.le)
    have h3 := hint_all.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le (hβ_pos.trans hR).le]
      exact ⟨(hY_neg_pos.trans (hY_neg_lt_β.trans hβ_lt_Y_pos)).le, hY_pos_lt_R.le⟩))
    rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    ring
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Asymptotics.hasPoincareExpansion_iff]
    have h1 := hpos_N 1 le_rfl
    rw [Asymptotics.hasPoincareExpansion_iff] at h1
    have hdecay : (fun x : ℝ ↦ x ^ (-(((2 * 1 + 1 : ℕ) : ℝ) / 2))) =O[atTop]
        (fun x : ℝ ↦ x ^ (-(((2 * 0 + 1 : ℕ) : ℝ) / 2))) :=
      Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _).le,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _).le]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)⟩
    have hlead :
        (fun x : ℝ ↦ ∑ k ∈ Finset.range 1, x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) •
            ((Real.sqrt Real.pi / Real.sqrt (a * Real.sqrt (1 + a))) *
              pochhammerReal (1 / 2) k * coeffAhatEven (-a) k)) =O[atTop]
          (fun x : ℝ ↦ x ^ (-(((2 * 0 + 1 : ℕ) : ℝ) / 2))) := by
      simp only [Finset.sum_range_one, smul_eq_mul]
      simpa only [mul_comm] using (Asymptotics.isBigO_refl
        (fun x : ℝ ↦ x ^ (-(((2 * 0 + 1 : ℕ) : ℝ) / 2))) atTop).const_mul_left
        ((Real.sqrt Real.pi / Real.sqrt (a * Real.sqrt (1 + a))) *
          pochhammerReal (1 / 2) 0 * coeffAhatEven (-a) 0)
    refine ((h1.trans hdecay).add hlead).congr_left fun x ↦ by simp [sub_zero]
  · exact hpos_N N hN

private lemma trig_mul_vertical_saddle_isBigO {a R : ℝ} (ha : 0 < a) (hR : saddleBeta a < R)
    {trig : ℝ → ℝ} (htrig : ∀ x, |trig x| ≤ 1) (N : ℕ) :
    (fun x : ℝ ↦
      Real.exp (x * saddleOmega a) *
          ((2 / Real.pi) * trig x *
            ∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) -
        (2 / Real.sqrt (Real.pi * a * Real.sqrt (1 + a))) * trig x *
          ∑ k ∈ Finset.range N, pochhammerReal (1 / 2) k * coeffAhatEven (-a) k *
            x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2))) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(((2 * N + 1 : ℕ) : ℝ) / 2))) := by
  have hvs := hasAllOrdersPoincareExpansion_vertical_saddle ha hR N
  rw [Asymptotics.hasPoincareExpansion_iff] at hvs
  have ht_O : (fun x : ℝ ↦ (2 / Real.pi) * trig x) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_iff.mpr ⟨2 / Real.pi, Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos zero_lt_two Real.pi_pos),
        norm_one, mul_one]
      exact mul_le_of_le_one_right (div_nonneg zero_le_two Real.pi_pos.le) (htrig x)⟩
  refine ((ht_O.mul hvs).congr_right fun _ ↦ one_mul _).congr_left fun x ↦ ?_
  have hsum_fac :
      (2 / Real.pi) * trig x *
          (∑ k ∈ Finset.range N, x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) •
            ((Real.sqrt Real.pi / Real.sqrt (a * Real.sqrt (1 + a))) *
              pochhammerReal (1 / 2) k * coeffAhatEven (-a) k)) =
        (2 / Real.sqrt (Real.pi * a * Real.sqrt (1 + a))) * trig x *
          ∑ k ∈ Finset.range N, pochhammerReal (1 / 2) k * coeffAhatEven (-a) k *
            x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, ← two_div_pi_mul_sqrt_pi_div_sqrt ha]; ring
  rw [mul_sub, hsum_fac]; ring

/-- **Theorem 7 Part 1** (Section 4, Eq. 4.4 ``, repaired with $\hat{A}_{2k}(-a)$):
for $a > 0$ and every $N \in \mathbb{N}$,
$\mathrm{e}^{x\Omega(a)} k_{ax}(-x) - \frac{2}{\sqrt{\pi a \sqrt{1+a}}}
\sin\left(\frac{\pi a x}{2}\right)
\sum_{k=0}^{N-1} \left(\frac{1}{2}\right)_k \hat{A}_{2k}(-a) x^{-(2k+1)/2}
= O(x^{-(2N+1)/2})$ as $x \to +\infty$. -/
theorem batemanK_neg_large_order_isBigO {a : ℝ} (ha : 0 < a) (N : ℕ) :
    (fun x : ℝ ↦
      Real.exp (x * saddleOmega a) * batemanK (a * x) (-x) -
        (2 / Real.sqrt (Real.pi * a * Real.sqrt (1 + a))) *
          Real.sin (Real.pi * a * x / 2) *
          ∑ k ∈ Finset.range N,
            pochhammerReal (1 / 2) k * coeffAhatEven (-a) k *
              x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2))) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(((2 * N + 1 : ℕ) : ℝ) / 2))) := by
  let R : ℝ := saddleBeta a + (saddleOmega a + 1) / a
  have hR_gt : saddleBeta a < R := by
    dsimp [R]; linarith [div_pos (add_pos (saddleOmega_pos ha) zero_lt_one) ha]
  have hR_pos : 0 < R := (saddleBeta_pos ha).trans hR_gt
  have haR_ge : saddleOmega a + 1 ≤ a * R := by
    dsimp [R]; rw [mul_add, mul_div_cancel₀ _ ha.ne']; linarith [mul_pos ha (saddleBeta_pos ha)]
  have hmain := trig_mul_vertical_saddle_isBigO ha hR_gt
    (fun x ↦ Real.abs_sin_le_one (Real.pi * a * x / 2)) N
  have htop_exp :
      (fun x : ℝ ↦ Real.exp (x * saddleOmega a) * ((2 / Real.pi) *
        (∫ ξ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))).re)) =O[atTop]
        (fun x : ℝ ↦ Real.exp (-1 * x)) :=
    ((Asymptotics.isBigO_refl (fun x : ℝ ↦ Real.exp (x * saddleOmega a)) atTop).mul
      ((Complex.reCLM.isBigO_comp _ _).trans
        (top_integral_exp_batemanPsiNeg_isBigO hR_pos haR_ge))).congr'
      (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply, Complex.reCLM_apply]; rw [Complex.re_ofReal_mul])
      (Eventually.of_forall fun x ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  refine (hmain.add (htop_exp.trans (isBigO_exp_neg_mul_rpow_neg zero_lt_one _))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [batemanK_neg_eq_rect ha.le hx hR_pos]; ring

/-- Case-1 erratum verification at $a = 1$: $\hat{A}_2(-1) \ne \hat{A}_2(1)$ (Theorem 7 Eqs. 4.4
and 4.5 omit the minus sign in $\hat{A}_{2k}(-a)$). -/
theorem coeffAhatEven_neg_one_ne_coeffAhatEven_one :
    coeffAhatEven (-1) 1 ≠ coeffAhatEven 1 1 := by
  have hneg : 0 < coeffAhatEven (-1) 1 := by
    rw [coeffAhatEven_one (by norm_num) (by norm_num)]
    have hnum : -(8 - 12 * (-1 : ℝ) + 9 * (-1 : ℝ) ^ 2) = -29 := by norm_num
    have hden : 24 * (-1 : ℝ) * (1 - (-1 : ℝ)) ^ (3 / 2 : ℝ) =
        -(24 * (2 : ℝ) ^ (3 / 2 : ℝ)) := by norm_num
    rw [hnum, hden, neg_div_neg_eq]; positivity
  have hpos : coeffAhatEven 1 1 = 0 := by simp [coeffAhatEven_def]
  linarith only [hneg, hpos]

/-- Case-1 erratum verification at $a = 1/2 \in (0, 1)$: $\hat{A}_2(-1/2) > 0 > \hat{A}_2(1/2)$,
so $\hat{A}_2(-1/2) \ne \hat{A}_2(1/2)$. -/
theorem coeffAhatEven_neg_half_ne_coeffAhatEven_half :
    coeffAhatEven (-(1 / 2)) 1 ≠ coeffAhatEven (1 / 2) 1 := by
  have hneg : 0 < coeffAhatEven (-(1 / 2)) 1 := by
    rw [coeffAhatEven_one (by norm_num) (by norm_num)]
    have hnum : -(8 - 12 * -(1 / 2 : ℝ) + 9 * (-(1 / 2 : ℝ)) ^ 2) = -(65 / 4) := by norm_num
    have hden : 24 * -(1 / 2 : ℝ) * (1 - -(1 / 2 : ℝ)) ^ (3 / 2 : ℝ) =
        -(12 * (3 / 2 : ℝ) ^ (3 / 2 : ℝ)) := by norm_num
    rw [hnum, hden, neg_div_neg_eq]; positivity
  have hpos : coeffAhatEven (1 / 2) 1 < 0 := by
    rw [coeffAhatEven_one (by norm_num) (by norm_num),
      show -(8 - 12 * (1 / 2 : ℝ) + 9 * (1 / 2 : ℝ) ^ 2) = -(17 / 4) by norm_num, neg_div]
    exact neg_lt_zero.mpr (by positivity)
  linarith only [hneg, hpos]

/-- Case-1 erratum disproof for Theorem 7 Eq. (4.4) (``): replacing $\hat{A}_{2k}(-a)$
by the misprinted $\hat{A}_{2k}(a)$ fails the $N = 2$ remainder bound $O(x^{-5/2})$ at
$a = 1/2$. -/
theorem not_batemanK_neg_large_order_printed_pos_a_isBigO :
    ¬ ((fun x : ℝ ↦
        Real.exp (x * saddleOmega (1 / 2)) * batemanK ((1 / 2) * x) (-x) -
          (2 / Real.sqrt (Real.pi * (1 / 2) * Real.sqrt (1 + 1 / 2))) *
            Real.sin (Real.pi * (1 / 2) * x / 2) *
            ∑ k ∈ Finset.range 2,
              pochhammerReal (1 / 2) k * coeffAhatEven (1 / 2) k *
                x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2))) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(((2 * 2 + 1 : ℕ) : ℝ) / 2)))) := by
  intro hbad
  let c : ℝ := (2 / Real.sqrt (Real.pi * (1 / 2) * Real.sqrt (1 + 1 / 2))) *
    (1 / 2) * (coeffAhatEven (-(1 / 2)) 1 - coeffAhatEven (1 / 2) 1)
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (div_pos zero_lt_two (Real.sqrt_pos.mpr
    (mul_pos (mul_pos Real.pi_pos (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))))).ne'
    (by norm_num)) (sub_ne_zero.mpr coeffAhatEven_neg_half_ne_coeffAhatEven_half)
  have hdiff_eq :
      (fun x : ℝ ↦ c * Real.sin (Real.pi * x / 4) * x ^ (-(3 / 2 : ℝ))) =O[atTop]
        (fun x : ℝ ↦ x ^ (-(5 / 2 : ℝ))) := by
    refine (hbad.sub (batemanK_neg_large_order_isBigO (a := 1 / 2) (by norm_num) 2)).congr'
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ by norm_num)
    dsimp only [c]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pochhammerReal_zero,
      coeffAhatEven_zero]
    rw [show pochhammerReal (1 / 2) 1 = 1 / 2 by
        rw [pochhammerReal_succ (1 / 2) 0, pochhammerReal_zero]; norm_num,
      show Real.pi * (1 / 2) * x / 2 = Real.pi * x / 4 by ring]
    norm_num; ring
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp hdiff_eq
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hK
  let m : ℕ := Nat.ceil (max X₀ (|K| / (|c| * (Real.sqrt 2 / 2)) + 1))
  let xm : ℝ := 4 * (m : ℝ) + 1
  have hxm_ge : X₀ ≤ xm := by
    have h1 : X₀ ≤ (m : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
    dsimp [xm]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hxm_pos : 0 < xm := by dsimp [xm]; positivity
  have hxm_gt : |K| / (|c| * (Real.sqrt 2 / 2)) < xm := by
    have h1 : |K| / (|c| * (Real.sqrt 2 / 2)) + 1 ≤ (m : ℝ) :=
      (le_max_right _ _).trans (Nat.le_ceil _)
    dsimp [xm]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsin_abs : |Real.sin (Real.pi * xm / 4)| = Real.sqrt 2 / 2 := by
    rw [show Real.pi * xm / 4 = Real.pi / 4 + (m : ℝ) * Real.pi by dsimp [xm]; ring]
    have hsin_m : Real.sin (Real.pi / 4 + (m : ℝ) * Real.pi) =
        (-1 : ℝ) ^ m * Real.sin (Real.pi / 4) := by
      induction m with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, ih,
          pow_succ]; ring
    rw [hsin_m, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Real.sin_pi_div_four,
      abs_of_pos (by positivity)]
  have hbm := hX₀ xm hxm_ge
  rw [Real.norm_eq_abs, abs_mul, abs_mul, hsin_abs,
    abs_of_pos (Real.rpow_pos_of_pos hxm_pos _),
    Real.norm_of_nonneg (Real.rpow_pos_of_pos hxm_pos _).le,
    show xm ^ (-(3 / 2 : ℝ)) = xm * xm ^ (-(5 / 2 : ℝ)) by
      nth_rw 2 [← Real.rpow_one xm]; rw [← Real.rpow_add hxm_pos]; congr 1; norm_num] at hbm
  have hle_K : |c| * (Real.sqrt 2 / 2) * xm ≤ |K| :=
    (le_of_mul_le_mul_right (by linarith only [hbm])
      (Real.rpow_pos_of_pos hxm_pos (-(5 / 2 : ℝ)))).trans (le_abs_self K)
  have hxm_le : xm ≤ |K| / (|c| * (Real.sqrt 2 / 2)) :=
    (le_div_iff₀ (mul_pos (abs_pos.mpr hc_ne) (by positivity))).mpr (by linarith only [hle_K])
  linarith only [hxm_gt, hxm_le]

/-- **Theorem 7 Part 2 (Imaginary-Axis Poincaré Expansion)** (Section 4, Eqs. 4.3 & 4.5,
``, ``): for $a > 0$, $h_{ax}(-x)$ has the all-orders Poincaré expansion
along $x^{-(2k+1)}$ with coefficients
$k \mapsto -\frac{2}{\pi} \frac{(2k)!\,C_k(-a)}{(1 + a)^{2k+1}}$. -/
theorem hasAllOrdersPoincareExpansion_havelockH_neg_large_order {a : ℝ} (ha : 0 < a) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-((2 * k + 1 : ℕ) : ℝ)))
      (fun x : ℝ ↦ havelockH (a * x) (-x))
      (fun k : ℕ ↦
        -(2 / Real.pi) * ((2 * k).factorial : ℝ) * coeffC (-a) k / (1 + a) ^ (2 * k + 1)) := by
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  let R : ℝ := saddleBeta a + (saddleOmega a + 1) / a
  have hR_pos : 0 < R := (saddleBeta_pos ha).trans (by
    dsimp [R]; linarith [div_pos (add_pos (saddleOmega_pos ha) zero_lt_one) ha])
  have haR_ge : saddleOmega a + 1 ≤ a * R := by
    dsimp [R]; rw [mul_add, mul_div_cancel₀ _ ha.ne']; linarith [mul_pos ha (saddleBeta_pos ha)]
  have hmono : MonotoneOn (fun y : ℝ ↦ (1 : ℝ) * (Real.tanh y - (-a) * y)) (Icc 0 R) := by
    have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ (1 : ℝ) * (Real.tanh t - (-a) * t))
        (1 - Real.tanh y ^ 2 + a) y := fun y ↦
      (((hasDerivAt_tanh_one_sub_sq y).sub ((hasDerivAt_id y).const_mul (-a))).const_mul
        1).congr_deriv (by simp)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt) fun y _ ↦ ?_
    rw [(hderiv y).deriv]
    have h1 : Real.tanh y ^ 2 ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one (sq_pos_of_pos (Real.cosh_pos y))]
      linarith [Real.cosh_sq_sub_sinh_sq y]
    linarith only [h1, ha]
  have him_scaled := (integral_exp_tanh_sub_isBigO (a := -a) (s := 1) (y₀ := R)
    (by linarith) hR_pos hmono N).const_mul_left (-(2 / Real.pi))
  have hvert_O :
      (fun x : ℝ ↦ (2 / Real.pi) * Real.cos (Real.pi * a * x / 2) *
          ∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
    refine (Asymptotics.isBigO_iff.mpr ⟨(2 / Real.pi) * R,
      (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_⟩ : _ =O[atTop]
        fun x : ℝ ↦ Real.exp (-saddleOmega a * x)).trans
      (isBigO_exp_neg_mul_rpow_neg (saddleOmega_pos ha) _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (div_pos zero_lt_two Real.pi_pos),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R)
      (C := Real.exp (-saddleOmega a * x))
      (f := fun y : ℝ ↦ Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))) fun y hy ↦ by
        rw [Set.uIoc_of_le hR_pos.le] at hy
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
        have hge : saddleOmega a ≤ a * y + (Real.tanh y)⁻¹ := by
          rw [show saddleOmega a = a * saddleBeta a + (Real.tanh (saddleBeta a))⁻¹ by
            rw [tanh_saddleBeta ha, inv_inv, saddleOmega_def, saddleBeta_def]; ring]
          rcases le_or_gt y (saddleBeta a) with hle_β | hgt_β
          · exact phi_vertical_ge_of_le_saddleBeta ha hy.1 hle_β le_rfl
          · exact phi_vertical_ge_of_ge_saddleBeta ha le_rfl hgt_β.le
        linarith [mul_le_mul_of_nonneg_left hge hx.le]
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hR_pos] at hle
    calc 2 / Real.pi * |Real.cos (Real.pi * a * x / 2)| *
            |∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + (Real.tanh y)⁻¹)))|
        ≤ 2 / Real.pi * 1 * (Real.exp (-saddleOmega a * x) * R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
            (div_nonneg zero_le_two Real.pi_pos.le)) hle (abs_nonneg _) (by positivity)
      _ = 2 / Real.pi * R * Real.exp (-saddleOmega a * x) := by ring
  have htop_O :
      (fun x : ℝ ↦ -((2 / Real.pi) * (∫ ξ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))).im)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) :=
    (((Complex.imCLM.isBigO_comp _ _).trans
      (top_integral_exp_batemanPsiNeg_isBigO hR_pos haR_ge)).neg_left.trans
      (isBigO_exp_neg_mul_rpow_neg (add_pos (saddleOmega_pos ha) zero_lt_one) _)).congr_left
      fun x ↦ by dsimp only [Function.comp_apply, Complex.imCLM_apply]; rw [Complex.im_ofReal_mul]
  refine ((him_scaled.add hvert_O).add htop_O).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hsum_eq : -(2 / Real.pi) * (∑ k ∈ Finset.range N,
      ((2 * k).factorial : ℝ) * coeffC (-a) k / (1 * (1 - -a) * x) ^ (2 * k + 1)) =
      ∑ k ∈ Finset.range N, x ^ (-((2 * k + 1 : ℕ) : ℝ)) •
        (-(2 / Real.pi) * ((2 * k).factorial : ℝ) * coeffC (-a) k / (1 + a) ^ (2 * k + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, one_mul, show 1 - -a = 1 + a by ring, mul_pow, Real.rpow_neg hx.le,
      Real.rpow_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [havelockH_neg_eq_rect ha.le hx hR_pos,
    show (∫ η in (0 : ℝ)..R, Real.exp (-(x * (1 * (Real.tanh η - -a * η))))) =
      ∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + Real.tanh y))) from
      intervalIntegral.integral_congr fun y _ ↦ by congr 2; ring,
    mul_sub, hsum_eq]
  ring

/-- **Theorem 7 Part 2 (Exponentially Small Saddle Contribution to $h_{ax}(-x)$)** (Section 4,
first line of Eq. 4.5, ``, repaired with $\hat{A}_{2k}(-a)$): after subtracting the
imaginary-axis contribution $-\frac{2}{\pi} \int_0^R \mathrm{e}^{-x(a y + \tanh y)}\,\mathrm{d}y$
for any $R \ge \beta(a) + (\Omega(a) + 1) / a$, the residual has the exponentially small saddle
expansion with cosine prefactor. -/
theorem havelockH_neg_large_order_sub_imAxis_isBigO {a R : ℝ} (ha : 0 < a)
    (hR : saddleBeta a + (saddleOmega a + 1) / a ≤ R) (N : ℕ) :
    (fun x : ℝ ↦
      Real.exp (x * saddleOmega a) *
          (havelockH (a * x) (-x) +
            (2 / Real.pi) * ∫ y in (0 : ℝ)..R, Real.exp (-(x * (a * y + Real.tanh y)))) -
        (2 / Real.sqrt (Real.pi * a * Real.sqrt (1 + a))) *
          Real.cos (Real.pi * a * x / 2) *
          ∑ k ∈ Finset.range N,
            pochhammerReal (1 / 2) k * coeffAhatEven (-a) k *
              x ^ (-(((2 * k + 1 : ℕ) : ℝ) / 2))) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(((2 * N + 1 : ℕ) : ℝ) / 2))) := by
  have hR_gt : saddleBeta a < R := by
    linarith [div_pos (add_pos (saddleOmega_pos ha) zero_lt_one) ha, hR]
  have hR_pos : 0 < R := (saddleBeta_pos ha).trans hR_gt
  have haR_ge : saddleOmega a + 1 ≤ a * R := by
    have h1 := mul_le_mul_of_nonneg_left hR ha.le
    rw [mul_add, mul_div_cancel₀ _ ha.ne'] at h1
    linarith [mul_pos ha (saddleBeta_pos ha), h1]
  have hmain := trig_mul_vertical_saddle_isBigO ha hR_gt
    (fun x ↦ Real.abs_cos_le_one (Real.pi * a * x / 2)) N
  have htop_exp :
      (fun x : ℝ ↦ -(Real.exp (x * saddleOmega a) * ((2 / Real.pi) *
        (∫ ξ in (0 : ℝ)..(Real.pi / 2),
          Complex.exp ((x : ℂ) * batemanPsiNeg a ((ξ : ℂ) + (R : ℂ) * Complex.I))).im))) =O[atTop]
        (fun x : ℝ ↦ Real.exp (-1 * x)) :=
    ((((Asymptotics.isBigO_refl (fun x : ℝ ↦ Real.exp (x * saddleOmega a)) atTop).mul
      ((Complex.imCLM.isBigO_comp _ _).trans
        (top_integral_exp_batemanPsiNeg_isBigO hR_pos haR_ge)))).neg_left).congr'
      (Eventually.of_forall fun x ↦ by
        dsimp only [Function.comp_apply, Complex.imCLM_apply]; rw [Complex.im_ofReal_mul])
      (Eventually.of_forall fun x ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
  refine (hmain.add (htop_exp.trans (isBigO_exp_neg_mul_rpow_neg zero_lt_one _))).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) EventuallyEq.rfl
  dsimp only; rw [havelockH_neg_eq_rect ha.le hx hR_pos]; ring

/-- Case-1 erratum disproof for Theorem 7 Eq. (4.5) (``, line 480): using the misprinted
denominator $(x(1+a))^{k+1}$ instead of $(x(1+a))^{2k+1}$ fails the $O(x^{-3})$ bound at
$a = 1, N = 2$. -/
theorem not_havelockH_neg_large_order_printed_k_exp_isBigO :
    ¬ ((fun x : ℝ ↦
        havelockH (1 * x) (-x) -
          (-(2 / Real.pi) *
            ∑ k ∈ Finset.range 2,
              ((2 * k).factorial : ℝ) * coeffC (-1) k /
                ((1 + 1) * x) ^ (k + 1))) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(3 : ℝ)))) := by
  intro hbad
  have hgood := hasAllOrdersPoincareExpansion_havelockH_neg_large_order (a := 1) zero_lt_one 1
  rw [Asymptotics.hasPoincareExpansion_iff] at hgood
  have hgood' :
      (fun x : ℝ ↦ havelockH (1 * x) (-x) - (-(2 / Real.pi) * (1 / ((1 + 1) * x)))) =O[atTop]
        (fun x : ℝ ↦ x ^ (-(3 : ℝ))) := by
    refine hgood.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      (Eventually.of_forall fun _ ↦ by norm_num)
    dsimp only
    simp only [Finset.sum_range_one, mul_zero, Nat.factorial_zero, Nat.cast_one, coeffC_zero,
      zero_add, pow_one, mul_one, smul_eq_mul, Real.rpow_neg hx.le, Real.rpow_one]
    ring
  have hlead :
      (fun x : ℝ ↦ (1 / (2 * Real.pi)) * x ^ (-(2 : ℝ))) =O[atTop]
        (fun x : ℝ ↦ x ^ (-(3 : ℝ))) := by
    refine (hbad.sub hgood').congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      EventuallyEq.rfl
    dsimp only
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero,
      Nat.factorial_zero, Nat.cast_one, coeffC_zero, pow_one, mul_one, coeffC_one]
    rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num, Real.rpow_neg hx.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [Real.pi_pos.ne', hx.ne']; ring
  obtain ⟨K, hK⟩ := Asymptotics.isBigO_iff.mp hlead
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hK
  let x : ℝ := max (max X₀ 1) (2 * Real.pi * |K| + 1)
  have hx_ge : X₀ ≤ x := (le_max_left _ _).trans (le_max_left _ _)
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hx_gt : 2 * Real.pi * |K| < x := by
    linarith [le_max_right (max X₀ 1) (2 * Real.pi * |K| + 1)]
  have hbx := hX₀ x hx_ge
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos _).le,
    show x ^ (-(2 : ℝ)) = x * x ^ (-(3 : ℝ)) by
      nth_rw 2 [← Real.rpow_one x]; rw [← Real.rpow_add hx_pos]; congr 1; norm_num] at hbx
  have h2 : (1 / (2 * Real.pi)) * x ≤ |K| :=
    (le_of_mul_le_mul_right (by linarith only [hbx])
      (Real.rpow_pos_of_pos hx_pos (-(3 : ℝ)))).trans (le_abs_self K)
  have h3 : x ≤ 2 * Real.pi * |K| := by
    have hmul := mul_le_mul_of_nonneg_left h2 (mul_pos zero_lt_two Real.pi_pos).le
    rwa [← mul_assoc, mul_one_div_cancel (mul_pos zero_lt_two Real.pi_pos).ne', one_mul] at hmul
  linarith only [hx_gt, h3]

end Papers.arxiv_2109_00529

end
