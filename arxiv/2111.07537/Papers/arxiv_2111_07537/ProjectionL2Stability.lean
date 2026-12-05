module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongyong Cai, Jingrun Chen, Cheng Wang,
   Changjian Xie, "Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for
   The Landau-Lifshitz Equation with Large Damping Parameters", arXiv:2111.07537,
   https://arxiv.org/abs/2111.07537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07537.Prelims

/-!
# Landau–Lifshitz BDF2 Linear Projection Scheme: $\ell^2$ Projection Stability

A-priori $\ell^\infty$ and gradient $\ell^4$ bounds, pure 3D inner-product proof of the
$\ell^2$ sphere-projection stability estimate, and the cross-time projection inner-product
estimate for the BDF2 linear projection schemes of Cai–Chen–Wang–Xie (`arXiv:2111.07537`):

1. **A-priori bounds**: `proj_apriori_linf_bound`, `vecNorm_sub_one_le_of_linf`,
   `vecNorm_sub_projUnitSphere_le`, `vecNorm_sub_projUnitSphere_le_of_linf`,
   `proj_apriori_grad_l4_bound`, and `gridGradL4Norm_tilde_m_le`.
2. **Projection $\ell^2$ stability**: `pointwise_proj_l2_stability`, `proj_l2_stability`, and
   `proj_l2_stability_exists_k`.
3. **Cross-time projection inner-product bound**: `pointwise_proj_cross_time_inner_le` and
   `proj_cross_time_inner_le`.
4. **Non-vacuity witness**: `proj_l2_stability_nonvacuity_witness`.

## Source correspondence

* `manuscript_arXiv.tex` (`\label{lem 6-0}`, `\label{lem 7-0}`,
  Appendix A & Appendix B):
  * `\label{a priori-0}`–`\label{a priori-0-2}`: `proj_apriori_linf_bound`
  * `\label{lem 6-1-0}`–`\label{lem 6-1}`: `vecNorm_sub_one_le_of_linf`,
    `proj_apriori_grad_l4_bound`, `gridGradL4Norm_tilde_m_le`
  * `\label{lem 6-2}` (`\label{lem 6-3}`, `\label{lem 6-3-5}`): `pointwise_proj_l2_stability`,
    `proj_l2_stability`, `proj_l2_stability_exists_k`
  * `\label{lem 7-1}` (`\label{a priori-n-1}`–`\label{lem 7-4-2}`):
    `pointwise_proj_cross_time_inner_le`, `proj_cross_time_inner_le`.

## Formalization Notes

* None on the stated inequalities under the compiled mesh-ratio condition `k ≤ C₂ h` (part of
  `C₁ h ≤ k ≤ C₂ h`). Rather than the planar-angle notation in Appendices A–B, the proofs here
  use exact 3D inner-product identities (`2 * (e ⬝ᵥ m) = -|e|^2` and `2 * (u ⬝ᵥ e) = |e|^2`),
  establishing both `(lem 6-2)` and `(lem 7-1)` directly in `ℝ^3`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. A-Priori $\ell^\infty$, Sphere-Distance, and Gradient $\ell^4$ Bounds -/

section APrioriBounds

private lemma rpow_inv_le_rpow_of_le {h k C p : ℝ} (hh : 0 < h) (hk : 0 < k) (hC : 0 < C)
    (hk_le : k ≤ C * h) (hp : 0 ≤ p) :
    h ^ (-p) ≤ C ^ p * k ^ (-p) := by
  have hinv_le : h⁻¹ ≤ C * k⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hh hk]
    linarith
  rw [Real.rpow_neg hh.le, ← Real.inv_rpow hh.le, Real.rpow_neg hk.le, ← Real.inv_rpow hk.le,
    ← Real.mul_rpow hC.le (inv_nonneg.mpr hk.le)]
  exact Real.rpow_le_rpow (inv_nonneg.mpr hh.le) hinv_le hp

/-- A-priori `ℓ^∞` bound `(a priori-0-2)`: if `‖tilde_e‖_2 ≤ 2 k^{15/8}` and
`‖∇_h tilde_e‖_2 ≤ (1/2) k^{11/8}` with `k ≤ C₂ h` and `540 √C₂ k^{1/8} ≤ 1`, then
`‖tilde_e‖_∞ ≤ (1/4) k^{3/4}`. -/
theorem proj_apriori_linf_bound (N : ℕ) (hN : 0 < N) {C₂ k : ℝ} (hC₂ : 0 < C₂)
    (hk_pos : 0 < k) (hk_le1 : k ≤ 1)
    (hk_small : 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1)
    (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ))) {tilde_e : GridVec N}
    (hl2 : gridL2Norm N (1 / (N : ℝ)) tilde_e ≤ 2 * k ^ (15 / 8 : ℝ))
    (hgrad : gridGradL2Norm N (1 / (N : ℝ)) tilde_e ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) :
    gridLinfNorm tilde_e ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) := by
  set h : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos zero_lt_one hN_pos
  have hinv := gridLinfNorm_le_h1_inverse N hN tilde_e
  dsimp only at hinv
  change gridLinfNorm tilde_e ≤ 54 * h ^ (-1 / 2 : ℝ) *
    (gridL2Norm N h tilde_e + gridGradL2Norm N h tilde_e) at hinv
  have hk_pow : k ^ (15 / 8 : ℝ) ≤ k ^ (11 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hk_pos hk_le1 (by norm_num)
  have hsum_le : gridL2Norm N h tilde_e + gridGradL2Norm N h tilde_e ≤
      (5 / 2 : ℝ) * k ^ (11 / 8 : ℝ) := by
    linarith
  have hh_inv : h ^ (-1 / 2 : ℝ) ≤ Real.sqrt C₂ * k ^ (-1 / 2 : ℝ) := by
    have hr := rpow_inv_le_rpow_of_le hh_pos hk_pos hC₂ hk_C₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [← Real.sqrt_eq_rpow, show -(1 / 2 : ℝ) = -1 / 2 by norm_num] using hr
  have hcomb : 54 * h ^ (-1 / 2 : ℝ) * (gridL2Norm N h tilde_e + gridGradL2Norm N h tilde_e) ≤
      135 * Real.sqrt C₂ * (k ^ (-1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) := by
    have hmul : 54 * h ^ (-1 / 2 : ℝ) * (gridL2Norm N h tilde_e + gridGradL2Norm N h tilde_e) ≤
        54 * (Real.sqrt C₂ * k ^ (-1 / 2 : ℝ)) * ((5 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh_inv (by norm_num)) hsum_le
        (add_nonneg (gridL2Norm_nonneg N h tilde_e) (gridGradL2Norm_nonneg N h tilde_e))
        (mul_nonneg (by norm_num)
          (mul_nonneg (Real.sqrt_nonneg C₂) (Real.rpow_nonneg hk_pos.le _)))
    linarith [show 54 * (Real.sqrt C₂ * k ^ (-1 / 2 : ℝ)) * ((5 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) =
      135 * Real.sqrt C₂ * (k ^ (-1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) by ring]
  have hk_exp : k ^ (-1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) = k ^ (1 / 8 : ℝ) * k ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
    norm_num
  have hfinal : 135 * Real.sqrt C₂ * (k ^ (-1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) ≤
      (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) := by
    rw [hk_exp]
    have hfac : 135 * Real.sqrt C₂ * (k ^ (1 / 8 : ℝ) * k ^ (3 / 4 : ℝ)) =
        (1 / 4 : ℝ) * (540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ)) * k ^ (3 / 4 : ℝ) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right
      (by linarith : (1 / 4 : ℝ) * (540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ)) ≤ 1 / 4)
      (Real.rpow_nonneg hk_pos.le _)
  exact hinv.trans (hcomb.trans hfinal)

/-- Pointwise norm bounds `(lem 6-1-0)` on `tilde_m` from the `ℓ^∞` error estimate
`‖um - tilde_m‖_∞ ≤ (1/4) k^{3/4}`: `|1 - |tilde_m(p)|| ≤ (1/4) k^{3/4}`,
`3/4 ≤ |tilde_m(p)| ≤ 5/4`, and `tilde_m(p) ≠ 0`. -/
theorem vecNorm_sub_one_le_of_linf {N : ℕ} {k : ℝ} (hk_pos : 0 < k) (hk_le1 : k ≤ 1)
    {um tilde_m : GridVec N} (hum : ∀ p, vecNorm (um p) = 1)
    (hinf : gridLinfNorm (um - tilde_m) ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ))
    (p : Fin N × Fin N × Fin N) :
    |1 - vecNorm (tilde_m p)| ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) ∧
      (3 / 4 : ℝ) ≤ vecNorm (tilde_m p) ∧
      vecNorm (tilde_m p) ≤ (5 / 4 : ℝ) ∧
      tilde_m p ≠ 0 := by
  have hpt : vecNorm (um p - tilde_m p) ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) :=
    (vecNorm_le_gridLinfNorm (um - tilde_m) p).trans hinf
  have habs : |1 - vecNorm (tilde_m p)| ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) := by
    have hsub := abs_vecNorm_sub_le (um p) (tilde_m p)
    rw [hum p] at hsub
    exact hsub.trans hpt
  have hk34 : k ^ (3 / 4 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_one hk_pos.le hk_le1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have habs14 : |1 - vecNorm (tilde_m p)| ≤ (1 / 4 : ℝ) := by linarith
  have hbd := abs_sub_le_iff.mp habs14
  have hne : tilde_m p ≠ 0 := by
    intro h0
    rw [h0, vecNorm_zero] at hbd
    linarith
  exact ⟨habs, by linarith, by linarith, hne⟩

/-- Pointwise factor-2 comparison between the projected error `um - projUnitSphere tilde_m` and
the unprojected error `um - tilde_m` at any cell where `|um(p)| = 1`. -/
theorem vecNorm_sub_projUnitSphere_le {N : ℕ} {um tilde_m : GridVec N}
    {p : Fin N × Fin N × Fin N} (hum : vecNorm (um p) = 1) :
    vecNorm (um p - projUnitSphere tilde_m p) ≤ 2 * vecNorm (um p - tilde_m p) := by
  by_cases hv : tilde_m p = 0
  · rw [projUnitSphere_apply, hv, vecNorm_zero, div_zero, zero_smul, sub_zero, hum]
    norm_num
  · set v := tilde_m p
    set m := projUnitSphere tilde_m p
    have hv_pos : 0 < vecNorm v :=
      lt_of_le_of_ne (vecNorm_nonneg v) (fun h ↦ hv (vecNorm_eq_zero.mp h.symm))
    have hm_norm : vecNorm m = 1 := vecNorm_projUnitSphere hv
    have hv_eq : v = vecNorm v • m := by
      dsimp only [m]
      rw [projUnitSphere_apply, smul_smul, mul_one_div_cancel hv_pos.ne', one_smul]
    have hmv : m - v = (1 - vecNorm v) • m := by
      conv_lhs => rw [hv_eq]
      rw [sub_smul, one_smul]
    have hmv_norm : vecNorm (m - v) = |1 - vecNorm v| := by
      rw [hmv, vecNorm_smul, hm_norm, mul_one]
    have hsub_le : vecNorm (m - v) ≤ vecNorm (um p - v) := by
      rw [hmv_norm, ← hum]
      exact abs_vecNorm_sub_le (um p) v
    have hsplit : um p - m = (um p - v) - (m - v) := by ring
    rw [hsplit]
    exact (vecNorm_sub_le (um p - v) (m - v)).trans (by linarith)

/-- Pointwise `ℓ^∞` bound on the projected error `um(p) - projUnitSphere tilde_m(p)` from
`‖um - tilde_m‖_∞ ≤ (1/4) k^{3/4}`. -/
theorem vecNorm_sub_projUnitSphere_le_of_linf {N : ℕ} {k : ℝ}
    {um tilde_m : GridVec N} (hum : ∀ p, vecNorm (um p) = 1)
    (hinf : gridLinfNorm (um - tilde_m) ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ))
    (p : Fin N × Fin N × Fin N) :
    vecNorm (um p - projUnitSphere tilde_m p) ≤ (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ) := by
  have h1 := vecNorm_sub_projUnitSphere_le (um := um) (tilde_m := tilde_m) (hum p)
  have h2 : vecNorm (um p - tilde_m p) ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) :=
    (vecNorm_le_gridLinfNorm (um - tilde_m) p).trans hinf
  linarith

/-- A-priori gradient `ℓ^4` bound `(lem 6-1-1)`: if `‖∇_h tilde_e‖_2 ≤ (1/2) k^{11/8}` with
`k ≤ C₂ h` and `C₂^{3/4} k^{1/8} ≤ 2`, then `‖∇_h tilde_e‖_4 ≤ k^{1/2}`. -/
theorem proj_apriori_grad_l4_bound (N : ℕ) (hN : 0 < N) {C₂ k : ℝ} (hC₂ : 0 < C₂)
    (hk_pos : 0 < k) (hk_small4 : C₂ ^ (3 / 4 : ℝ) * k ^ (1 / 8 : ℝ) ≤ 2)
    (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ))) {tilde_e : GridVec N}
    (hgrad : gridGradL2Norm N (1 / (N : ℝ)) tilde_e ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) :
    gridGradL4Norm N (1 / (N : ℝ)) tilde_e ≤ k ^ (1 / 2 : ℝ) := by
  set h : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos zero_lt_one hN_pos
  have hinv := gridGradL4Norm_le_inv_l2 N hh_pos tilde_e
  have hh_inv : h ^ (-3 / 4 : ℝ) ≤ C₂ ^ (3 / 4 : ℝ) * k ^ (-3 / 4 : ℝ) := by
    have hr := rpow_inv_le_rpow_of_le hh_pos hk_pos hC₂ hk_C₂ (by norm_num : (0 : ℝ) ≤ 3 / 4)
    simpa only [show (-(3 / 4 : ℝ)) = (-3 / 4 : ℝ) by norm_num] using hr
  have hmul : h ^ (-3 / 4 : ℝ) * gridGradL2Norm N h tilde_e ≤
      (C₂ ^ (3 / 4 : ℝ) * k ^ (-3 / 4 : ℝ)) * ((1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) :=
    mul_le_mul hh_inv hgrad (gridGradL2Norm_nonneg N h tilde_e)
      (mul_nonneg (Real.rpow_nonneg hC₂.le _) (Real.rpow_nonneg hk_pos.le _))
  have hk_exp : k ^ (-3 / 4 : ℝ) * k ^ (11 / 8 : ℝ) = k ^ (1 / 8 : ℝ) * k ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
    norm_num
  have hfinal : (C₂ ^ (3 / 4 : ℝ) * k ^ (-3 / 4 : ℝ)) * ((1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) ≤
      k ^ (1 / 2 : ℝ) := by
    have hrearr : (C₂ ^ (3 / 4 : ℝ) * k ^ (-3 / 4 : ℝ)) * ((1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) =
        ((1 / 2 : ℝ) * (C₂ ^ (3 / 4 : ℝ) * k ^ (1 / 8 : ℝ))) * k ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, mul_left_comm (k ^ (-3 / 4 : ℝ)) (1 / 2 : ℝ), hk_exp]
      ring
    rw [hrearr]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hk_pos.le _) (by linarith)
  exact hinv.trans (hmul.trans hfinal)

/-- Uniform `W_h^{1,4}` bound `(lem 6-1)` on `tilde_m` when `‖∇_h um‖_4 ≤ Cstar`. -/
theorem gridGradL4Norm_tilde_m_le (N : ℕ) (hN : 0 < N) {C₂ k Cstar : ℝ} (hC₂ : 0 < C₂)
    (hk_pos : 0 < k) (hk_le1 : k ≤ 1)
    (hk_small4 : C₂ ^ (3 / 4 : ℝ) * k ^ (1 / 8 : ℝ) ≤ 2)
    (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ))) {um tilde_m : GridVec N}
    (hum : gridGradL4Norm N (1 / (N : ℝ)) um ≤ Cstar)
    (hgrad : gridGradL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) :
    gridGradL4Norm N (1 / (N : ℝ)) tilde_m ≤ Cstar + 1 := by
  have hh_nn : 0 ≤ (1 / (N : ℝ)) := div_nonneg zero_le_one (Nat.cast_nonneg N)
  have hsub := gridGradL4Norm_sub_le N hh_nn um (um - tilde_m)
  have hsplit : um - (um - tilde_m) = tilde_m := by ring
  rw [hsplit] at hsub
  have hl4 := proj_apriori_grad_l4_bound N hN hC₂ hk_pos hk_small4 hk_C₂ hgrad
  have hk12 : k ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_one hk_pos.le hk_le1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

end APrioriBounds

/-! ### 2. Pure 3D Inner-Product Proof of $\ell^2$ Projection Stability (`(lem 6-2)`) -/

section ProjectionL2Stability

private lemma unit_sub_unit_dot_right {u m : Fin 3 → ℝ} (hu : vecNorm u = 1)
    (hm : vecNorm m = 1) :
    2 * ((u - m) ⬝ᵥ m) = -vecSqNorm (u - m) := by
  have hu2 : vecSqNorm u = 1 := by rw [← vecNorm_sq, hu]; norm_num
  have hm2 : vecSqNorm m = 1 := by rw [← vecNorm_sq, hm]; norm_num
  have hsq : vecSqNorm (u - m) = 2 - 2 * (u ⬝ᵥ m) := by
    rw [vecSqNorm_sub, hu2, hm2]; ring
  have hdot : (u - m) ⬝ᵥ m = u ⬝ᵥ m - 1 := by
    rw [sub_dotProduct, ← vecSqNorm_apply, hm2]
  linarith

private lemma unit_dot_unit_sub_right {u m : Fin 3 → ℝ} (hu : vecNorm u = 1)
    (hm : vecNorm m = 1) :
    2 * (u ⬝ᵥ (u - m)) = vecSqNorm (u - m) := by
  have h1 := unit_sub_unit_dot_right hu hm
  have h2 : u ⬝ᵥ (u - m) = vecSqNorm (u - m) + (u - m) ⬝ᵥ m := by
    simp only [vecSqNorm_apply, dotProduct_sub, sub_dotProduct, dotProduct_comm m u]
    ring
  linarith

private lemma proj_radial_diff {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    let m := (1 / vecNorm v) • v
    m - v = (1 - vecNorm v) • m ∧ vecNorm m = 1 ∧ vecNorm (m - v) = |1 - vecNorm v| := by
  intro m
  have hv_pos : 0 < vecNorm v :=
    lt_of_le_of_ne (vecNorm_nonneg v) (fun h ↦ hv (vecNorm_eq_zero.mp h.symm))
  have hm_norm : vecNorm m = 1 := by
    dsimp only [m]
    rw [vecNorm_smul, abs_of_pos (one_div_pos.mpr hv_pos), one_div_mul_cancel hv_pos.ne']
  have hv_eq : v = vecNorm v • m := by
    dsimp only [m]
    rw [smul_smul, mul_one_div_cancel hv_pos.ne', one_smul]
  have hmv : m - v = (1 - vecNorm v) • m := by
    calc m - v = m - vecNorm v • m := congrArg (m - ·) hv_eq
      _ = (1 - vecNorm v) • m := by rw [sub_smul, one_smul]
  have hmv_norm : vecNorm (m - v) = |1 - vecNorm v| := by
    rw [hmv, vecNorm_smul, hm_norm, mul_one]
  exact ⟨hmv, hm_norm, hmv_norm⟩

/-- Pointwise 3D projection `ℓ^2` stability inequality in `ℝ^3`: if `|u| = 1`, `v ≠ 0`,
`m = v / |v|`, `e = u - m`, `tilde_e = u - v`, and `|e| ≤ (1/2) k^{3/4}`, then
`(1 - k^{5/4}) |e|^2 + (1 - k^{1/4}) |tilde_e - e|^2 ≤ |tilde_e|^2`. -/
theorem pointwise_proj_l2_stability {u v : Fin 3 → ℝ} (hu : vecNorm u = 1) (hv : v ≠ 0)
    {k : ℝ} (hk_pos : 0 < k)
    (he_le : vecNorm (u - (1 / vecNorm v) • v) ≤ (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ)) :
    let m := (1 / vecNorm v) • v
    let e := u - m
    let tilde_e := u - v
    (1 - k ^ (5 / 4 : ℝ)) * vecSqNorm e + (1 - k ^ (1 / 4 : ℝ)) * vecSqNorm (tilde_e - e) ≤
      vecSqNorm tilde_e := by
  intro m e tilde_e
  obtain ⟨hmv, hm_norm, hmv_norm⟩ := proj_radial_diff hv
  set c := tilde_e - e
  have hc_mv : c = m - v := by dsimp only [c, tilde_e, e]; ring
  have hc_eq : c = (1 - vecNorm v) • m := hc_mv.trans hmv
  have hc_norm : vecNorm c = |1 - vecNorm v| := by rw [hc_mv]; exact hmv_norm
  have hdot_id : 2 * (e ⬝ᵥ c) = -(1 - vecNorm v) * vecSqNorm e := by
    rw [hc_eq, dotProduct_smul, smul_eq_mul,
      show 2 * ((1 - vecNorm v) * (e ⬝ᵥ m)) = (1 - vecNorm v) * (2 * (e ⬝ᵥ m)) by ring,
      unit_sub_unit_dot_right hu hm_norm]
    ring
  have h2abs : 2 * |e ⬝ᵥ c| = vecNorm c * vecNorm e ^ 2 := by
    rw [show 2 * |e ⬝ᵥ c| = |(2 : ℝ) * (e ⬝ᵥ c)| by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      hdot_id, neg_mul, abs_neg, abs_mul, abs_of_nonneg (vecSqNorm_nonneg e),
      ← hc_norm, ← vecNorm_sq]
  have h2abs_le : 2 * |e ⬝ᵥ c| ≤
      k ^ (5 / 4 : ℝ) * vecSqNorm e + k ^ (1 / 4 : ℝ) * vecSqNorm c := by
    have hmul : vecNorm c * vecNorm e ^ 2 ≤
        (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ) * vecNorm c * vecNorm e := by
      rw [sq, ← mul_assoc]
      have hle : vecNorm c * vecNorm e * vecNorm e ≤
          vecNorm c * vecNorm e * ((1 / 2 : ℝ) * k ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left he_le (mul_nonneg (vecNorm_nonneg c) (vecNorm_nonneg e))
      linarith
    set A := (1 / 2 : ℝ) * k ^ (5 / 8 : ℝ) * vecNorm e
    set B := (1 / 2 : ℝ) * k ^ (1 / 8 : ℝ) * vecNorm c
    have hAB : 2 * A * B = (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ) * vecNorm c * vecNorm e := by
      dsimp only [A, B]
      have hpow : k ^ (5 / 8 : ℝ) * k ^ (1 / 8 : ℝ) = k ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      calc 2 * ((1 / 2 : ℝ) * k ^ (5 / 8 : ℝ) * vecNorm e) *
            ((1 / 2 : ℝ) * k ^ (1 / 8 : ℝ) * vecNorm c)
          = (1 / 2 : ℝ) * (k ^ (5 / 8 : ℝ) * k ^ (1 / 8 : ℝ)) * vecNorm c * vecNorm e := by ring
        _ = (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ) * vecNorm c * vecNorm e := by rw [hpow]
    have hamgm : 2 * A * B ≤ A ^ 2 + B ^ 2 := by nlinarith [sq_nonneg (A - B)]
    have hA2 : A ^ 2 = (1 / 4 : ℝ) * k ^ (5 / 4 : ℝ) * vecSqNorm e := by
      dsimp only [A]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (k ^ (5 / 8 : ℝ)) 2,
        ← Real.rpow_mul hk_pos.le, show (5 / 8 : ℝ) * (2 : ℕ) = 5 / 4 by norm_num, vecNorm_sq]
      ring
    have hB2 : B ^ 2 = (1 / 4 : ℝ) * k ^ (1 / 4 : ℝ) * vecSqNorm c := by
      dsimp only [B]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (k ^ (1 / 8 : ℝ)) 2,
        ← Real.rpow_mul hk_pos.le, show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num, vecNorm_sq]
      ring
    have hk54_nn : 0 ≤ k ^ (5 / 4 : ℝ) * vecSqNorm e :=
      mul_nonneg (Real.rpow_nonneg hk_pos.le _) (vecSqNorm_nonneg e)
    have hk14_nn : 0 ≤ k ^ (1 / 4 : ℝ) * vecSqNorm c :=
      mul_nonneg (Real.rpow_nonneg hk_pos.le _) (vecSqNorm_nonneg c)
    rw [h2abs]
    linarith
  have hsq_exp : vecSqNorm tilde_e = vecSqNorm e + 2 * (e ⬝ᵥ c) + vecSqNorm c := by
    have hsum : tilde_e = e + c := by dsimp only [c]; ring
    rw [hsum, vecSqNorm_add]
  have hneg_abs : -|e ⬝ᵥ c| ≤ e ⬝ᵥ c := neg_abs_le (e ⬝ᵥ c)
  linarith

/-- Discrete `ℓ^2` stability of the unit-sphere projection `(lem 6-2)` (`lem 6-0` first
inequality): under the a-priori estimates `‖tilde_e‖_2 ≤ 2 k^{15/8}` and
`‖∇_h tilde_e‖_2 ≤ (1/2) k^{11/8}` with `k ≤ C₂ h` and `540 √C₂ k^{1/8} ≤ 1`,
`(1 - k^{5/4}) ‖e‖_2^2 + (1 - k^{1/4}) ‖tilde_e - e‖_2^2 ≤ ‖tilde_e‖_2^2`. -/
theorem proj_l2_stability (N : ℕ) (hN : 0 < N) {C₂ k : ℝ} (hC₂ : 0 < C₂)
    (hk_pos : 0 < k) (hk_le1 : k ≤ 1)
    (hk_small : 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1)
    (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ))) (um tilde_m : GridVec N)
    (hum : ∀ p, vecNorm (um p) = 1)
    (hl2 : gridL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ 2 * k ^ (15 / 8 : ℝ))
    (hgrad : gridGradL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ)) :
    let h : ℝ := 1 / (N : ℝ)
    let e := um - projUnitSphere tilde_m
    let tilde_e := um - tilde_m
    (1 - k ^ (5 / 4 : ℝ)) * gridNormSq N h e +
        (1 - k ^ (1 / 4 : ℝ)) * gridNormSq N h (tilde_e - e) ≤
      gridNormSq N h tilde_e := by
  intro h e tilde_e
  have hinf := proj_apriori_linf_bound N hN hC₂ hk_pos hk_le1 hk_small hk_C₂ hl2 hgrad
  have hh_nn : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg N)
  have hpt : ∀ p : Fin N × Fin N × Fin N,
      (1 - k ^ (5 / 4 : ℝ)) * vecSqNorm (e p) +
        (1 - k ^ (1 / 4 : ℝ)) * vecSqNorm ((tilde_e - e) p) ≤ vecSqNorm (tilde_e p) := fun p ↦ by
    have hm_bd := vecNorm_sub_one_le_of_linf hk_pos hk_le1 hum hinf p
    have he_bd := vecNorm_sub_projUnitSphere_le_of_linf hum hinf p
    have he_le : vecNorm (um p - (1 / vecNorm (tilde_m p)) • tilde_m p) ≤
        (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ) := by
      simpa only [projUnitSphere_apply] using he_bd
    simpa only [e, tilde_e, Pi.sub_apply, projUnitSphere_apply] using
      pointwise_proj_l2_stability (hum p) hm_bd.2.2.2 hk_pos he_le
  have hsum : ∑ p : Fin N × Fin N × Fin N, ((1 - k ^ (5 / 4 : ℝ)) * vecSqNorm (e p) +
      (1 - k ^ (1 / 4 : ℝ)) * vecSqNorm ((tilde_e - e) p)) ≤
      ∑ p : Fin N × Fin N × Fin N, vecSqNorm (tilde_e p) :=
    Finset.sum_le_sum fun p _ ↦ hpt p
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (pow_nonneg hh_nn 3)
  rw [mul_add, mul_left_comm (h ^ 3) (1 - k ^ (5 / 4 : ℝ)),
    mul_left_comm (h ^ 3) (1 - k ^ (1 / 4 : ℝ)), ← gridNormSq_apply, ← gridNormSq_apply,
    ← gridNormSq_apply] at hmul
  exact hmul

/-- Sufficiently-small `k` existential version of `proj_l2_stability` for any `C₂ > 0`. -/
theorem proj_l2_stability_exists_k {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∃ k₀ > 0, k₀ ≤ 1 ∧ ∀ (N : ℕ) (_ : 0 < N) (k : ℝ),
      0 < k → k ≤ k₀ → k ≤ C₂ * (1 / (N : ℝ)) →
      ∀ um tilde_m : GridVec N, (∀ p, vecNorm (um p) = 1) →
        gridL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ 2 * k ^ (15 / 8 : ℝ) →
        gridGradL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) →
        let h : ℝ := 1 / (N : ℝ)
        let e := um - projUnitSphere tilde_m
        let tilde_e := um - tilde_m
        (1 - k ^ (5 / 4 : ℝ)) * gridNormSq N h e +
            (1 - k ^ (1 / 4 : ℝ)) * gridNormSq N h (tilde_e - e) ≤
          gridNormSq N h tilde_e := by
  let c := (1 / (540 * Real.sqrt C₂)) ^ 8
  have hden : 0 < 540 * Real.sqrt C₂ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hC₂)
  refine ⟨min 1 c, lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  intro N hN k hk_pos hk_le hk_C₂ um tilde_m hum hl2 hgrad
  have hk_small : 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1 := by
    have hr := Real.rpow_le_rpow hk_pos.le (hk_le.trans (min_le_right _ _))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have hc18 : c ^ (1 / 8 : ℝ) = 1 / (540 * Real.sqrt C₂) := by
      dsimp only [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hc18] at hr
    calc 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ)
        ≤ 540 * Real.sqrt C₂ * (1 / (540 * Real.sqrt C₂)) :=
          mul_le_mul_of_nonneg_left hr hden.le
      _ = 1 := mul_one_div_cancel hden.ne'
  exact proj_l2_stability N hN hC₂ hk_pos (hk_le.trans (min_le_left _ _)) hk_small hk_C₂
    um tilde_m hum hl2 hgrad

end ProjectionL2Stability

/-! ### 3. Pure 3D Inner-Product Proof of Cross-Time Projection Estimate (`(lem 7-1)`) -/

section CrossTimeProjection

/-- Pointwise 3D cross-time projection inner-product estimate in `ℝ^3`: if `|u₂| = 1`,
`v₁, v₂ ≠ 0`, `|e₁|, |e₂| ≤ (1/2) k^{3/4}`, and `|u₁ - u₂| ≤ (1/4) k^{7/8}` with `0 < k ≤ 1`,
then `|(tilde_e₁ - e₁) ⬝ᵥ e₂| ≤ k^{5/4} |e₂|^2 + k^{1/4} |tilde_e₁ - e₁|^2`. -/
theorem pointwise_proj_cross_time_inner_le {u₁ u₂ v₁ v₂ : Fin 3 → ℝ}
    (hu₂ : vecNorm u₂ = 1) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    {k : ℝ} (hk_pos : 0 < k) (hk_le1 : k ≤ 1)
    (he₁ : vecNorm (u₁ - (1 / vecNorm v₁) • v₁) ≤ (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ))
    (he₂ : vecNorm (u₂ - (1 / vecNorm v₂) • v₂) ≤ (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ))
    (hdu : vecNorm (u₁ - u₂) ≤ (1 / 4 : ℝ) * k ^ (7 / 8 : ℝ)) :
    let e₁ := u₁ - (1 / vecNorm v₁) • v₁
    let e₂ := u₂ - (1 / vecNorm v₂) • v₂
    let tilde_e₁ := u₁ - v₁
    |(tilde_e₁ - e₁) ⬝ᵥ e₂| ≤
      k ^ (5 / 4 : ℝ) * vecSqNorm e₂ + k ^ (1 / 4 : ℝ) * vecSqNorm (tilde_e₁ - e₁) := by
  intro e₁ e₂ tilde_e₁
  set m₁ := (1 / vecNorm v₁) • v₁
  set m₂ := (1 / vecNorm v₂) • v₂
  obtain ⟨hmv₁, _, hmv₁_norm⟩ := proj_radial_diff hv₁
  obtain ⟨_, hm₂_norm, _⟩ := proj_radial_diff hv₂
  set c₁ := tilde_e₁ - e₁
  have hc₁_mv : c₁ = m₁ - v₁ := by dsimp only [c₁, tilde_e₁, e₁]; ring
  have hc₁_eq : c₁ = (1 - vecNorm v₁) • m₁ := hc₁_mv.trans hmv₁
  have hc₁_norm : vecNorm c₁ = |1 - vecNorm v₁| := by rw [hc₁_mv]; exact hmv₁_norm
  have hm₁_decomp : m₁ = -e₁ + (u₁ - u₂) + u₂ := by dsimp only [e₁]; ring
  have hdot_m₁ : m₁ ⬝ᵥ e₂ = (-e₁) ⬝ᵥ e₂ + (u₁ - u₂) ⬝ᵥ e₂ + u₂ ⬝ᵥ e₂ := by
    conv_lhs => rw [hm₁_decomp]
    simp only [add_dotProduct]
  have ht1 : |(-e₁) ⬝ᵥ e₂| ≤ (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ) * vecNorm e₂ := by
    have hcs := abs_dotProduct_le (-e₁) e₂
    rw [vecNorm_neg] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right he₁ (vecNorm_nonneg e₂))
  have ht2 : |(u₁ - u₂) ⬝ᵥ e₂| ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) * vecNorm e₂ := by
    have hk_pow : k ^ (7 / 8 : ℝ) ≤ k ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hk_pos hk_le1 (by norm_num)
    exact (abs_dotProduct_le (u₁ - u₂) e₂).trans
      (mul_le_mul_of_nonneg_right (hdu.trans (by linarith)) (vecNorm_nonneg e₂))
  have ht3 : |u₂ ⬝ᵥ e₂| ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) * vecNorm e₂ := by
    have hud : u₂ ⬝ᵥ e₂ = (1 / 2 : ℝ) * vecSqNorm e₂ := by
      have h2 := unit_dot_unit_sub_right hu₂ hm₂_norm
      linarith
    rw [hud, abs_of_nonneg (mul_nonneg (by norm_num) (vecSqNorm_nonneg e₂)), ← vecNorm_sq, sq]
    have hle := mul_le_mul_of_nonneg_right he₂ (vecNorm_nonneg e₂)
    linarith
  have hm₁_dot_le : |m₁ ⬝ᵥ e₂| ≤ k ^ (3 / 4 : ℝ) * vecNorm e₂ := by
    have htri : |(-e₁) ⬝ᵥ e₂ + (u₁ - u₂) ⬝ᵥ e₂ + u₂ ⬝ᵥ e₂| ≤
        |(-e₁) ⬝ᵥ e₂| + |(u₁ - u₂) ⬝ᵥ e₂| + |u₂ ⬝ᵥ e₂| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [hdot_m₁]
    linarith
  have hc₁_dot_le : |c₁ ⬝ᵥ e₂| ≤ k ^ (3 / 4 : ℝ) * vecNorm c₁ * vecNorm e₂ := by
    conv_lhs => rw [hc₁_eq]
    rw [smul_dotProduct, smul_eq_mul, abs_mul, ← hc₁_norm]
    exact (mul_le_mul_of_nonneg_left hm₁_dot_le (vecNorm_nonneg c₁)).trans_eq (by ring)
  set A := k ^ (1 / 8 : ℝ) * vecNorm c₁
  set B := k ^ (5 / 8 : ℝ) * vecNorm e₂
  have hAB : A * B = k ^ (3 / 4 : ℝ) * vecNorm c₁ * vecNorm e₂ := by
    dsimp only [A, B]
    have hpow : k ^ (1 / 8 : ℝ) * k ^ (5 / 8 : ℝ) = k ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc (k ^ (1 / 8 : ℝ) * vecNorm c₁) * (k ^ (5 / 8 : ℝ) * vecNorm e₂)
        = (k ^ (1 / 8 : ℝ) * k ^ (5 / 8 : ℝ)) * vecNorm c₁ * vecNorm e₂ := by ring
      _ = k ^ (3 / 4 : ℝ) * vecNorm c₁ * vecNorm e₂ := by rw [hpow]
  have hamgm : A * B ≤ A ^ 2 + B ^ 2 := by
    nlinarith [sq_nonneg (A - B), sq_nonneg A, sq_nonneg B]
  have hA2 : A ^ 2 = k ^ (1 / 4 : ℝ) * vecSqNorm c₁ := by
    dsimp only [A]
    rw [mul_pow, ← Real.rpow_natCast (k ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hk_pos.le,
      show (1 / 8 : ℝ) * (2 : ℕ) = 1 / 4 by norm_num, vecNorm_sq]
  have hB2 : B ^ 2 = k ^ (5 / 4 : ℝ) * vecSqNorm e₂ := by
    dsimp only [B]
    rw [mul_pow, ← Real.rpow_natCast (k ^ (5 / 8 : ℝ)) 2, ← Real.rpow_mul hk_pos.le,
      show (5 / 8 : ℝ) * (2 : ℕ) = 5 / 4 by norm_num, vecNorm_sq]
  linarith

/-- Cross-time projection inner-product bound `(lem 7-1)` (`lem 7-0`):
under the a-priori bounds on `um₁ - tilde_m₁`, `um₂ - tilde_m₂`, and
`‖um₁ - um₂‖_∞ ≤ (1/4) k^{7/8}` with `k ≤ C₂ h` and `540 √C₂ k^{1/8} ≤ 1`,
`|⟨tilde_e₁ - e₁, e₂⟩| ≤ k^{5/4} ‖e₂‖_2^2 + k^{1/4} ‖tilde_e₁ - e₁‖_2^2`. -/
theorem proj_cross_time_inner_le (N : ℕ) (hN : 0 < N) {C₂ k : ℝ} (hC₂ : 0 < C₂)
    (hk_pos : 0 < k) (hk_le1 : k ≤ 1)
    (hk_small : 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1)
    (hk_C₂ : k ≤ C₂ * (1 / (N : ℝ))) (um₁ um₂ tilde_m₁ tilde_m₂ : GridVec N)
    (hum₁ : ∀ p, vecNorm (um₁ p) = 1) (hum₂ : ∀ p, vecNorm (um₂ p) = 1)
    (hl2_1 : gridL2Norm N (1 / (N : ℝ)) (um₁ - tilde_m₁) ≤ 2 * k ^ (15 / 8 : ℝ))
    (hgrad_1 : gridGradL2Norm N (1 / (N : ℝ)) (um₁ - tilde_m₁) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ))
    (hl2_2 : gridL2Norm N (1 / (N : ℝ)) (um₂ - tilde_m₂) ≤ 2 * k ^ (15 / 8 : ℝ))
    (hgrad_2 : gridGradL2Norm N (1 / (N : ℝ)) (um₂ - tilde_m₂) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ))
    (hdum : gridLinfNorm (um₁ - um₂) ≤ (1 / 4 : ℝ) * k ^ (7 / 8 : ℝ)) :
    let h : ℝ := 1 / (N : ℝ)
    let e₁ := um₁ - projUnitSphere tilde_m₁
    let e₂ := um₂ - projUnitSphere tilde_m₂
    let tilde_e₁ := um₁ - tilde_m₁
    |gridInner N h (tilde_e₁ - e₁) e₂| ≤
      k ^ (5 / 4 : ℝ) * gridNormSq N h e₂ + k ^ (1 / 4 : ℝ) * gridNormSq N h (tilde_e₁ - e₁) := by
  intro h e₁ e₂ tilde_e₁
  have hinf₁ := proj_apriori_linf_bound N hN hC₂ hk_pos hk_le1 hk_small hk_C₂ hl2_1 hgrad_1
  have hinf₂ := proj_apriori_linf_bound N hN hC₂ hk_pos hk_le1 hk_small hk_C₂ hl2_2 hgrad_2
  have hh_nn : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg N)
  have hpt : ∀ p : Fin N × Fin N × Fin N,
      |(tilde_e₁ p - e₁ p) ⬝ᵥ e₂ p| ≤
        k ^ (5 / 4 : ℝ) * vecSqNorm (e₂ p) +
          k ^ (1 / 4 : ℝ) * vecSqNorm ((tilde_e₁ - e₁) p) := fun p ↦ by
    have hm₁_bd := vecNorm_sub_one_le_of_linf hk_pos hk_le1 hum₁ hinf₁ p
    have hm₂_bd := vecNorm_sub_one_le_of_linf hk_pos hk_le1 hum₂ hinf₂ p
    have he₁_bd := vecNorm_sub_projUnitSphere_le_of_linf hum₁ hinf₁ p
    have he₂_bd := vecNorm_sub_projUnitSphere_le_of_linf hum₂ hinf₂ p
    have hdu_pt : vecNorm (um₁ p - um₂ p) ≤ (1 / 4 : ℝ) * k ^ (7 / 8 : ℝ) :=
      (vecNorm_le_gridLinfNorm (um₁ - um₂) p).trans hdum
    have he₁' : vecNorm (um₁ p - (1 / vecNorm (tilde_m₁ p)) • tilde_m₁ p) ≤
        (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ) := by
      simpa only [projUnitSphere_apply] using he₁_bd
    have he₂' : vecNorm (um₂ p - (1 / vecNorm (tilde_m₂ p)) • tilde_m₂ p) ≤
        (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ) := by
      simpa only [projUnitSphere_apply] using he₂_bd
    simpa only [e₁, e₂, tilde_e₁, Pi.sub_apply, projUnitSphere_apply] using
      pointwise_proj_cross_time_inner_le (hum₂ p) hm₁_bd.2.2.2 hm₂_bd.2.2.2
        hk_pos hk_le1 he₁' he₂' hdu_pt
  have hsum : ∑ p : Fin N × Fin N × Fin N, |(tilde_e₁ p - e₁ p) ⬝ᵥ e₂ p| ≤
      ∑ p : Fin N × Fin N × Fin N,
        (k ^ (5 / 4 : ℝ) * vecSqNorm (e₂ p) +
          k ^ (1 / 4 : ℝ) * vecSqNorm ((tilde_e₁ - e₁) p)) :=
    Finset.sum_le_sum fun p _ ↦ hpt p
  have htri : |∑ p : Fin N × Fin N × Fin N, (tilde_e₁ p - e₁ p) ⬝ᵥ e₂ p| ≤
      ∑ p : Fin N × Fin N × Fin N, |(tilde_e₁ p - e₁ p) ⬝ᵥ e₂ p| :=
    Finset.abs_sum_le_sum_abs _ _
  have hle := htri.trans hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg hh_nn 3)
  rw [gridInner_apply, abs_mul, abs_of_nonneg (pow_nonneg hh_nn 3)]
  simp only [Pi.sub_apply]
  rw [mul_add, mul_left_comm (h ^ 3) (k ^ (5 / 4 : ℝ)),
    mul_left_comm (h ^ 3) (k ^ (1 / 4 : ℝ)), ← gridNormSq_apply, ← gridNormSq_apply] at hmul
  exact hmul

end CrossTimeProjection

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

private lemma constant_gridGradL2Norm_zero {N : ℕ} (h : ℝ) (v : Fin 3 → ℝ) :
    gridGradL2Norm N h (fun _ ↦ v) = 0 := by
  have hx : vecFwdDiffX N h (fun _ ↦ v) = 0 := by
    ext p a; rw [vecFwdDiffX_apply, Pi.zero_apply]; split_ifs <;> simp
  have hy : vecFwdDiffY N h (fun _ ↦ v) = 0 := by
    ext p a; rw [vecFwdDiffY_apply, Pi.zero_apply]; split_ifs <;> simp
  have hz : vecFwdDiffZ N h (fun _ ↦ v) = 0 := by
    ext p a; rw [vecFwdDiffZ_apply, Pi.zero_apply]; split_ifs <;> simp
  rw [gridGradL2Norm_apply, gridGradNormSq_eq_sum_diff, hx, hy, hz, gridNormSq_zero, add_zero,
    add_zero, Real.sqrt_zero]

private lemma vecSqNorm_triple (x y z : ℝ) :
    vecSqNorm ![x, y, z] = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [vecSqNorm_eq_sum]; rfl

private lemma constant_gridNormSq_eq {N : ℕ} (hN : 0 < N) (v : Fin 3 → ℝ) :
    gridNormSq N (1 / (N : ℝ)) (fun _ ↦ v) = vecSqNorm v := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [gridNormSq_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hN_pos.ne']

private lemma constant_gridL2Norm_eq {N : ℕ} (hN : 0 < N) (v : Fin 3 → ℝ) :
    gridL2Norm N (1 / (N : ℝ)) (fun _ ↦ v) = vecNorm v := by
  rw [gridL2Norm_apply, constant_gridNormSq_eq hN v, vecNorm_apply]

private lemma constant_gridLinfNorm_eq {N : ℕ} (hN : 0 < N) (v : Fin 3 → ℝ) :
    gridLinfNorm (N := N) (fun _ ↦ v) = vecNorm v := by
  have : Nonempty (Fin N × Fin N × Fin N) := ⟨(⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩)⟩
  apply le_antisymm
  · rw [gridLinfNorm_le_iff (vecNorm_nonneg v)]
    intro _; exact le_rfl
  · exact vecNorm_le_gridLinfNorm (fun _ ↦ v) (Classical.arbitrary _)

private lemma pow_540_inv_rpow (r : ℝ) :
    (1 / ((540 ^ 8 : ℕ) : ℝ)) ^ r = (1 / (540 : ℝ)) ^ ((8 : ℝ) * r) := by
  rw [show (1 / ((540 ^ 8 : ℕ) : ℝ)) = (1 / (540 : ℝ)) ^ 8 by push_cast; ring,
    ← Real.rpow_natCast (1 / (540 : ℝ)) 8, ← Real.rpow_mul (by norm_num)]
  simp only [Nat.cast_ofNat]

private lemma const_sub_projUnitSphere {N : ℕ} (u v : Fin 3 → ℝ) :
    (fun _ : Fin N × Fin N × Fin N ↦ u) - projUnitSphere (fun _ ↦ v) =
      fun _ ↦ u - (1 / vecNorm v) • v := by
  ext p; simp only [Pi.sub_apply, projUnitSphere_apply]

/-- Joint non-vacuity witness showing that all hypotheses of `proj_l2_stability` and
`proj_cross_time_inner_le` are simultaneously satisfiable with distinct `um₁ ≠ um₂` and
non-zero projection and radial errors. -/
theorem proj_l2_stability_nonvacuity_witness :
    ∃ (N : ℕ) (C₂ k : ℝ) (um₁ um₂ tilde_m₁ tilde_m₂ : GridVec N),
      0 < N ∧ 0 < C₂ ∧ 0 < k ∧ k ≤ 1 ∧
      540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1 ∧
      k ≤ C₂ * (1 / (N : ℝ)) ∧
      (∀ p, vecNorm (um₁ p) = 1) ∧
      (∀ p, vecNorm (um₂ p) = 1) ∧
      um₁ ≠ um₂ ∧
      0 < gridNormSq N (1 / (N : ℝ)) (um₁ - projUnitSphere tilde_m₁) ∧
      0 < gridNormSq N (1 / (N : ℝ)) ((um₁ - tilde_m₁) - (um₁ - projUnitSphere tilde_m₁)) ∧
      0 < gridNormSq N (1 / (N : ℝ)) (um₂ - projUnitSphere tilde_m₂) ∧
      gridL2Norm N (1 / (N : ℝ)) (um₁ - tilde_m₁) ≤ 2 * k ^ (15 / 8 : ℝ) ∧
      gridGradL2Norm N (1 / (N : ℝ)) (um₁ - tilde_m₁) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) ∧
      gridL2Norm N (1 / (N : ℝ)) (um₂ - tilde_m₂) ≤ 2 * k ^ (15 / 8 : ℝ) ∧
      gridGradL2Norm N (1 / (N : ℝ)) (um₂ - tilde_m₂) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) ∧
      gridLinfNorm (um₁ - um₂) ≤ (1 / 4 : ℝ) * k ^ (7 / 8 : ℝ) := by
  let N : ℕ := 540 ^ 8
  have hN : 0 < N := by positivity
  let a : ℝ := (N : ℝ)
  let k : ℝ := 1 / a
  let δ : ℝ := 1 / (540 : ℝ) ^ 15
  let u₁ : Fin 3 → ℝ := ![1, 0, 0]
  let u₂ : Fin 3 → ℝ := ![(a ^ 2 - 1) / (a ^ 2 + 1), (2 * a) / (a ^ 2 + 1), 0]
  let v₁ : Fin 3 → ℝ := ![1 - δ, δ, 0]
  let v₂ : Fin 3 → ℝ := ![(a ^ 2 - 1) / (a ^ 2 + 1), (2 * a) / (a ^ 2 + 1) - δ, 0]
  let um₁ : GridVec N := fun _ ↦ u₁
  let um₂ : GridVec N := fun _ ↦ u₂
  let tilde_m₁ : GridVec N := fun _ ↦ v₁
  let tilde_m₂ : GridVec N := fun _ ↦ v₂
  have hk18 : k ^ (1 / 8 : ℝ) = 1 / (540 : ℝ) := by
    rw [show k = 1 / ((540 ^ 8 : ℕ) : ℝ) from rfl, pow_540_inv_rpow]; norm_num
  have hk15 : k ^ (15 / 8 : ℝ) = δ := by
    rw [show k = 1 / ((540 ^ 8 : ℕ) : ℝ) from rfl, pow_540_inv_rpow]; norm_num [δ]
  have hk78 : k ^ (7 / 8 : ℝ) = 1 / (540 : ℝ) ^ 7 := by
    rw [show k = 1 / ((540 ^ 8 : ℕ) : ℝ) from rfl, pow_540_inv_rpow]; norm_num
  have hv1_pos : 0 < vecNorm v₁ := by
    rw [vecNorm_apply, Real.sqrt_pos]; dsimp only [v₁]; rw [vecSqNorm_triple]
    dsimp only [δ]; positivity
  refine ⟨N, 1, k, um₁, um₂, tilde_m₁, tilde_m₂, hN, zero_lt_one, by positivity, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [k, a, N]; norm_num
  · rw [Real.sqrt_one, hk18]; norm_num
  · simp only [one_mul]; exact le_rfl
  · intro _; dsimp only [um₁, u₁]; rw [vecNorm_apply, vecSqNorm_triple]; norm_num
  · intro _; dsimp only [um₂, u₂]; rw [vecNorm_apply, vecSqNorm_triple]
    have ha2 : (a ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    rw [show ((a ^ 2 - 1) / (a ^ 2 + 1)) ^ 2 + ((2 * a) / (a ^ 2 + 1)) ^ 2 + 0 ^ 2 = 1 by
      field_simp [ha2]; ring, Real.sqrt_one]
  · intro heq
    have h1 := congrFun (congrFun heq (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩)) 1
    change (0 : ℝ) = (2 * a) / (a ^ 2 + 1) at h1
    have hpos : (0 : ℝ) < (2 * a) / (a ^ 2 + 1) := by dsimp only [a, N]; positivity
    linarith
  · rw [show um₁ - projUnitSphere tilde_m₁ = fun _ ↦ u₁ - (1 / vecNorm v₁) • v₁ from
      const_sub_projUnitSphere u₁ v₁, constant_gridNormSq_eq hN]
    by_contra hle; push Not at hle
    have h1 := congrFun (vecSqNorm_eq_zero.mp (le_antisymm hle (vecSqNorm_nonneg _))) 1
    change (0 : ℝ) - (1 / vecNorm v₁) * δ = 0 at h1
    have hmul : 0 < (1 / vecNorm v₁) * δ :=
      mul_pos (one_div_pos.mpr hv1_pos) (by dsimp [δ]; positivity)
    linarith
  · have hv1_lt : vecNorm v₁ < 1 := by
      rw [vecNorm_apply, Real.sqrt_lt' zero_lt_one]; dsimp only [v₁]; rw [vecSqNorm_triple]
      dsimp only [δ]; norm_num
    have hv1_ne : v₁ ≠ 0 := fun h ↦ hv1_pos.ne' (by rw [h, vecNorm_zero])
    have heq_fn : (um₁ - tilde_m₁) - (um₁ - projUnitSphere tilde_m₁) =
        fun _ ↦ (1 / vecNorm v₁) • v₁ - v₁ := by
      rw [show um₁ - projUnitSphere tilde_m₁ = fun _ ↦ u₁ - (1 / vecNorm v₁) • v₁ from
        const_sub_projUnitSphere u₁ v₁]
      ext p i; simp only [Pi.sub_apply]; ring
    rw [heq_fn, constant_gridNormSq_eq hN, ← vecNorm_sq, (proj_radial_diff hv1_ne).2.2]
    exact sq_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hv1_lt.ne'))
  · rw [show um₂ - projUnitSphere tilde_m₂ = fun _ ↦ u₂ - (1 / vecNorm v₂) • v₂ from
      const_sub_projUnitSphere u₂ v₂, constant_gridNormSq_eq hN]
    by_contra hle; push Not at hle
    have h0 := vecSqNorm_eq_zero.mp (le_antisymm hle (vecSqNorm_nonneg _))
    have hc0 := congrFun h0 0
    have hc1 := congrFun h0 1
    change (a ^ 2 - 1) / (a ^ 2 + 1) - (1 / vecNorm v₂) * ((a ^ 2 - 1) / (a ^ 2 + 1)) = 0 at hc0
    change (2 * a) / (a ^ 2 + 1) - (1 / vecNorm v₂) * ((2 * a) / (a ^ 2 + 1) - δ) = 0 at hc1
    have ha_pos : (0 : ℝ) < (a ^ 2 - 1) / (a ^ 2 + 1) := by dsimp only [a, N]; norm_num
    have hs0 : 1 / vecNorm v₂ = 1 := by
      rcases mul_eq_zero.mp (show (1 - 1 / vecNorm v₂) * ((a ^ 2 - 1) / (a ^ 2 + 1)) = 0 by
        linarith) with h | h <;> linarith
    rw [hs0, one_mul] at hc1
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    linarith
  · have hdiff : u₁ - v₁ = ![δ, -δ, 0] := by ext i; fin_cases i <;> dsimp [u₁, v₁] <;> ring
    rw [show um₁ - tilde_m₁ = fun _ ↦ (u₁ - v₁) by rfl, constant_gridL2Norm_eq hN, hk15,
      hdiff, vecNorm_apply, Real.sqrt_le_iff]
    refine ⟨by dsimp only [δ]; positivity, ?_⟩
    rw [vecSqNorm_triple]; nlinarith [sq_nonneg δ]
  · rw [show um₁ - tilde_m₁ = fun _ ↦ (u₁ - v₁) by rfl, constant_gridGradL2Norm_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  · have hdiff : u₂ - v₂ = ![0, δ, 0] := by ext i; fin_cases i <;> dsimp [u₂, v₂] <;> ring
    rw [show um₂ - tilde_m₂ = fun _ ↦ (u₂ - v₂) by rfl, constant_gridL2Norm_eq hN, hk15,
      hdiff, vecNorm_apply, Real.sqrt_le_iff]
    refine ⟨by dsimp only [δ]; positivity, ?_⟩
    rw [vecSqNorm_triple]; nlinarith [sq_nonneg δ]
  · rw [show um₂ - tilde_m₂ = fun _ ↦ (u₂ - v₂) by rfl, constant_gridGradL2Norm_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)
  · have hdiff : u₁ - u₂ = ![2 / (a ^ 2 + 1), -(2 * a) / (a ^ 2 + 1), 0] := by
      ext i; fin_cases i <;> dsimp [u₁, u₂]
      · have ha2 : (a ^ 2 + 1 : ℝ) ≠ 0 := by positivity
        field_simp [ha2]; ring
      · ring
      · ring
    rw [show um₁ - um₂ = fun _ ↦ (u₁ - u₂) by rfl, constant_gridLinfNorm_eq hN, hk78,
      hdiff, vecNorm_apply, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [vecSqNorm_triple]; dsimp only [a, N]; norm_num

end NonVacuity

end Papers.arxiv_2111_07537
