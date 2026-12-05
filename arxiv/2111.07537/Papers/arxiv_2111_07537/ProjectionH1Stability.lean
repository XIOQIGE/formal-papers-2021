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

public import Papers.arxiv_2111_07537.ProjectionL2Stability

/-!
# Landau–Lifshitz BDF2 Linear Projection Scheme: $H_h^1$ Projection Stability

Proof of the discrete $H_h^1$ projection stability estimate `(lem 6-2-2)` (second inequality of
Lemma `lem 6-0`), its normed corollary `(bound-3-1)` (`gridGradL2Norm` form), and a non-constant
joint non-vacuity witness for the BDF2 linear projection schemes of Cai–Chen–Wang–Xie
(`arXiv:2111.07537`):

1. **Pointwise difference decomposition**: exact 3D algebraic identity decomposing the forward
   difference of `u - v / |v|` into a tangential projection of `D_α tilde_e`,
   `O(k^{3/4}) |D_α tilde_e|` remainders, and zero-order `|D_α um| · |tilde_e|` and
   `|D_α tilde_m| · |tilde_e|` terms.
2. **Directional and full $H_h^1$ stability**: `exists_proj_h1_stability` (`(lem 6-2-2)`),
   `exists_proj_h1_l2_norm_stability` (square-root `gridGradL2Norm` variant), and
   `exists_proj_h1_l2_norm_five_quarters` (`δ = 1/4` form used in `(bound-3-1)`).
3. **Non-vacuity witness**: `proj_h1_stability_nonvacuity_witness` with a smooth unit-sphere
   rational grid field and non-constant perturbation on a grid of size `N ≥ 2`.

## Source correspondence

* `manuscript_arXiv.tex` (`\label{lem 6-0}`, Appendix A,
  `\label{bound-3-1}`):
  * `\label{lem 6-2-2}` (`\label{lem 6-6}`–`\label{est-gradient-4-6}`):
    `exists_proj_h1_stability`, `exists_proj_h1_l2_norm_stability`
  * `\label{bound-3-1}` (`δ = 1/4`): `exists_proj_h1_l2_norm_five_quarters`.

## Formalization notes

* None on the stated inequalities `(lem 6-2-2)` and `(bound-3-1)`. Rather than using the nonlinear
  edge-average operator `A_x^{(2)}` and `(1 + C h^2)` approximations in `(est-J1-4)`, the proof
  here uses a pointwise algebraic splitting anchored at `(u₀, v₀)` and `(u₁, v₁)` where `1/h`
  only differentiates `um`, `|tilde_m|`, and `2 / (|tilde_m| + |tilde_m|^2)` on zero-order terms.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. Pointwise 3D Projection Difference Decomposition and Estimates -/

section PointwiseProjectionDiff

private lemma pointwise_proj_decomp {u v : Fin 3 → ℝ} (hu : vecNorm u = 1) (hv : v ≠ 0) :
    let r := vecNorm v
    let et := u - v
    let a := 2 / (r + r ^ 2)
    let b := 1 / (r + r ^ 2)
    u - (1 / r) • v = (1 / r) • et - (a * (u ⬝ᵥ et)) • u + (b * vecSqNorm et) • u := by
  intro r et a b
  have hr_pos : 0 < r :=
    lt_of_le_of_ne (vecNorm_nonneg v) (fun h ↦ hv (vecNorm_eq_zero.mp h.symm))
  have hr1_ne : r + r ^ 2 ≠ 0 := by positivity
  have hu2 : vecSqNorm u = 1 := by rw [← vecNorm_sq, hu]; norm_num
  have hr2 : r ^ 2 = 1 - 2 * (u ⬝ᵥ et) + vecSqNorm et := by
    have hv_eq : v = u - et := by dsimp only [et]; ring
    rw [show r ^ 2 = vecSqNorm v from vecNorm_sq v, hv_eq, vecSqNorm_sub, hu2]
  have hcoeff : 1 - 1 / r = -(a * (u ⬝ᵥ et)) + b * vecSqNorm et := by
    have h2 : 2 * (u ⬝ᵥ et) - vecSqNorm et = 1 - r ^ 2 := by linarith
    dsimp only [a, b]
    field_simp [hr_pos.ne', hr1_ne]
    nlinarith [h2]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, et]
  have hj := congrArg (· * u j) hcoeff
  nlinarith [hj]

private lemma pointwise_proj_diff_identity {u₀ u₁ v₀ v₁ : Fin 3 → ℝ} (h : ℝ)
    (hu₀ : vecNorm u₀ = 1) (hu₁ : vecNorm u₁ = 1) (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) :
    let r₀ := vecNorm v₀; let r₁ := vecNorm v₁
    let et₀ := u₀ - v₀; let et₁ := u₁ - v₁
    let a₀ := 2 / (r₀ + r₀ ^ 2); let a₁ := 2 / (r₁ + r₁ ^ 2)
    let b₀ := 1 / (r₀ + r₀ ^ 2); let b₁ := 1 / (r₁ + r₁ ^ 2)
    let du := h⁻¹ • (u₁ - u₀); let det := h⁻¹ • (et₁ - et₀)
    h⁻¹ • ((u₁ - (1 / r₁) • v₁) - (u₀ - (1 / r₀) • v₀)) =
      (det - (u₀ ⬝ᵥ det) • u₀) + (1 / r₁ - 1) • det - ((a₁ - 1) * (u₀ ⬝ᵥ det)) • u₀ +
      (b₁ * ((et₁ + et₀) ⬝ᵥ det)) • u₁ + (h⁻¹ * (1 / r₁ - 1 / r₀)) • et₀ -
      (a₁ * (u₀ ⬝ᵥ (et₁ - et₀))) • du - (a₁ * (du ⬝ᵥ et₁)) • u₁ -
      (h⁻¹ * (a₁ - a₀) * (u₀ ⬝ᵥ et₀)) • u₁ - (a₀ * (u₀ ⬝ᵥ et₀)) • du +
      (h⁻¹ * (b₁ - b₀) * vecSqNorm et₀) • u₁ + (b₀ * vecSqNorm et₀) • du := by
  intro r₀ r₁ et₀ et₁ a₀ a₁ b₀ b₁ du det
  have hsq_eq : vecSqNorm et₁ = vecSqNorm et₀ + (et₁ + et₀) ⬝ᵥ (et₁ - et₀) := by
    simp only [vecSqNorm_apply, add_dotProduct, dotProduct_sub, dotProduct_comm et₀ et₁]; ring
  have hdot_eq : u₁ ⬝ᵥ et₁ = u₀ ⬝ᵥ et₀ + (u₁ - u₀) ⬝ᵥ et₁ + u₀ ⬝ᵥ (et₁ - et₀) := by
    simp only [sub_dotProduct, dotProduct_sub]; ring
  have hraw : (u₁ - (1 / r₁) • v₁) - (u₀ - (1 / r₀) • v₀) =
      ((et₁ - et₀) - (u₀ ⬝ᵥ (et₁ - et₀)) • u₀) + (1 / r₁ - 1) • (et₁ - et₀) -
      ((a₁ - 1) * (u₀ ⬝ᵥ (et₁ - et₀))) • u₀ + (b₁ * ((et₁ + et₀) ⬝ᵥ (et₁ - et₀))) • u₁ +
      (1 / r₁ - 1 / r₀) • et₀ - (a₁ * (u₀ ⬝ᵥ (et₁ - et₀))) • (u₁ - u₀) -
      (a₁ * ((u₁ - u₀) ⬝ᵥ et₁)) • u₁ - ((a₁ - a₀) * (u₀ ⬝ᵥ et₀)) • u₁ -
      (a₀ * (u₀ ⬝ᵥ et₀)) • (u₁ - u₀) + ((b₁ - b₀) * vecSqNorm et₀) • u₁ +
      (b₀ * vecSqNorm et₀) • (u₁ - u₀) := by
    rw [pointwise_proj_decomp hu₁ hv₁, pointwise_proj_decomp hu₀ hv₀]
    change ((1 / r₁) • et₁ - (a₁ * (u₁ ⬝ᵥ et₁)) • u₁ + (b₁ * vecSqNorm et₁) • u₁) -
      ((1 / r₀) • et₀ - (a₀ * (u₀ ⬝ᵥ et₀)) • u₀ + (b₀ * vecSqNorm et₀) • u₀) = _
    rw [hdot_eq, hsq_eq]; ext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  ext j; have hj := congrFun hraw j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢; rw [hj]
  simp only [du, det, dotProduct_smul, smul_dotProduct, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

private lemma vecNorm_tangential_le {u w : Fin 3 → ℝ} (hu : vecNorm u = 1) :
    vecNorm (w - (u ⬝ᵥ w) • u) ≤ vecNorm w := by
  have hu2 : vecSqNorm u = 1 := by rw [← vecNorm_sq, hu]; norm_num
  have hsq : vecSqNorm (w - (u ⬝ᵥ w) • u) ≤ vecSqNorm w := by
    rw [vecSqNorm_sub, dotProduct_smul, smul_eq_mul, vecSqNorm_smul, hu2, dotProduct_comm w u]
    nlinarith [sq_nonneg (u ⬝ᵥ w)]
  rw [vecNorm_apply, vecNorm_apply]; exact Real.sqrt_le_sqrt hsq

private lemma pointwise_proj_diff_norm_le {u₀ u₁ v₀ v₁ : Fin 3 → ℝ} {h k : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hk1 : k ≤ 1)
    (hu₀ : vecNorm u₀ = 1) (hu₁ : vecNorm u₁ = 1) (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0)
    (hr₀_lo : (3 / 4 : ℝ) ≤ vecNorm v₀) (hr₀_hi : vecNorm v₀ ≤ (5 / 4 : ℝ))
    (hr₁_lo : (3 / 4 : ℝ) ≤ vecNorm v₁) (hr₁_hi : vecNorm v₁ ≤ (5 / 4 : ℝ))
    (h1r₁ : |1 - vecNorm v₁| ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ))
    (het₀ : vecNorm (u₀ - v₀) ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ))
    (het₁ : vecNorm (u₁ - v₁) ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ)) :
    let r₀ := vecNorm v₀; let r₁ := vecNorm v₁
    let et₀ := u₀ - v₀; let et₁ := u₁ - v₁
    let du := h⁻¹ • (u₁ - u₀); let dv := h⁻¹ • (v₁ - v₀)
    let det := h⁻¹ • (et₁ - et₀)
    let de := h⁻¹ • ((u₁ - (1 / r₁) • v₁) - (u₀ - (1 / r₀) • v₀))
    vecNorm de ≤ (1 + 2 * k ^ (3 / 4 : ℝ)) * vecNorm det +
      5 * vecNorm du * vecNorm et₀ + 4 * vecNorm du * vecNorm et₁ +
      10 * vecNorm dv * vecNorm et₀ := by
  intro r₀ r₁ et₀ et₁ du dv det de
  have hk34_nn : 0 ≤ k ^ (3 / 4 : ℝ) := Real.rpow_nonneg hk.le _
  have hk34_le1 : k ^ (3 / 4 : ℝ) ≤ 1 := by
    simpa using Real.rpow_le_one hk.le hk1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have het₀_le1 : vecNorm et₀ ≤ 1 := het₀.trans (by linarith)
  set a₀ := 2 / (r₀ + r₀ ^ 2); set a₁ := 2 / (r₁ + r₁ ^ 2)
  set b₀ := 1 / (r₀ + r₀ ^ 2); set b₁ := 1 / (r₁ + r₁ ^ 2)
  have ha₀_pos : 0 < a₀ := by dsimp [a₀]; positivity
  have ha₁_pos : 0 < a₁ := by dsimp [a₁]; positivity
  have hb₁_pos : 0 < b₁ := by dsimp [b₁]; positivity
  have hden₀ : (21 / 16 : ℝ) ≤ r₀ + r₀ ^ 2 := by nlinarith
  have hden₁ : (21 / 16 : ℝ) ≤ r₁ + r₁ ^ 2 := by nlinarith
  have ha₀_le : a₀ ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have ha₁_le : a₁ ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hb₀_le : b₀ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hb₁_le : b₁ ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have ha₁_sub1 : |a₁ - 1| ≤ (3 / 4 : ℝ) * k ^ (3 / 4 : ℝ) := by
    rw [show a₁ - 1 = (1 - r₁) * (r₁ + 2) / (r₁ + r₁ ^ 2) by
        dsimp [a₁]; rw [div_sub_one (by positivity)]; congr 1; ring,
      abs_div, abs_mul, abs_of_pos (by positivity : 0 < r₁ + r₁ ^ 2),
      abs_of_pos (by linarith : 0 < r₁ + 2), mul_div_assoc]
    have hfac : (r₁ + 2) / (r₁ + r₁ ^ 2) ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact (mul_le_mul h1r₁ hfac (by positivity) (by positivity)).trans_eq (by ring)
  have hr₁_sub1 : |1 / r₁ - 1| ≤ (1 / 3 : ℝ) * k ^ (3 / 4 : ℝ) := by
    rw [show 1 / r₁ - 1 = (1 - r₁) / r₁ by field_simp [show r₁ ≠ 0 by linarith],
      abs_div, abs_of_pos (by linarith : 0 < r₁), div_eq_mul_one_div]
    have hr1_inv : 1 / r₁ ≤ 4 / 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact (mul_le_mul h1r₁ hr1_inv (by positivity) (by positivity)).trans_eq (by ring)
  have hdv_r : h⁻¹ * |r₀ - r₁| ≤ vecNorm dv := by
    have hsub : |r₀ - r₁| ≤ vecNorm (v₁ - v₀) := by
      rw [abs_sub_comm]; exact abs_vecNorm_sub_le v₁ v₀
    calc h⁻¹ * |r₀ - r₁| ≤ h⁻¹ * vecNorm (v₁ - v₀) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hh.le)
      _ = vecNorm dv := by dsimp [dv]; rw [vecNorm_smul, abs_of_pos (inv_pos.mpr hh)]
  have hrinv_diff : |h⁻¹ * (1 / r₁ - 1 / r₀)| ≤ 2 * vecNorm dv := by
    rw [show 1 / r₁ - 1 / r₀ = (r₀ - r₁) / (r₀ * r₁) by
        field_simp [show r₀ ≠ 0 by linarith, show r₁ ≠ 0 by linarith],
      abs_mul, abs_of_pos (inv_pos.mpr hh), abs_div,
      abs_of_pos (by positivity : 0 < r₀ * r₁), ← mul_div_assoc, div_eq_mul_one_div]
    have hden_inv : 1 / (r₀ * r₁) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    exact (mul_le_mul hdv_r hden_inv (by positivity) (vecNorm_nonneg _)).trans_eq (by ring)
  have ha_diff : |h⁻¹ * (a₁ - a₀)| ≤ 5 * vecNorm dv := by
    rw [show a₁ - a₀ = 2 * (r₀ - r₁) * (1 + r₀ + r₁) / ((r₀ + r₀ ^ 2) * (r₁ + r₁ ^ 2)) by
        dsimp [a₀, a₁]; rw [div_sub_div _ _ (by positivity) (by positivity)]; congr 1 <;> ring,
      abs_mul, abs_of_pos (inv_pos.mpr hh), abs_div,
      abs_of_pos (by positivity : 0 < (r₀ + r₀ ^ 2) * (r₁ + r₁ ^ 2)), abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith : 0 < 1 + r₀ + r₁)]
    have hfac : 2 * (1 + r₀ + r₁) / ((r₀ + r₀ ^ 2) * (r₁ + r₁ ^ 2)) ≤ 5 :=
      (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    rw [show h⁻¹ * (2 * |r₀ - r₁| * (1 + r₀ + r₁) / ((r₀ + r₀ ^ 2) * (r₁ + r₁ ^ 2))) =
      (h⁻¹ * |r₀ - r₁|) * (2 * (1 + r₀ + r₁) / ((r₀ + r₀ ^ 2) * (r₁ + r₁ ^ 2))) by ring]
    exact (mul_le_mul hdv_r hfac (by positivity) (vecNorm_nonneg _)).trans_eq (by ring)
  have hb_diff : |h⁻¹ * (b₁ - b₀)| ≤ 3 * vecNorm dv := by
    rw [show b₁ - b₀ = (a₁ - a₀) / 2 by dsimp [a₀, a₁, b₀, b₁]; ring,
      show h⁻¹ * ((a₁ - a₀) / 2) = (h⁻¹ * (a₁ - a₀)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [vecNorm_nonneg dv]
  have hid := pointwise_proj_diff_identity h hu₀ hu₁ hv₀ hv₁; change de = _ at hid; rw [hid]
  have hdot_u₀ : ∀ w, |u₀ ⬝ᵥ w| ≤ vecNorm w := fun w ↦ by
    have hcs := abs_dotProduct_le u₀ w; rwa [hu₀, one_mul] at hcs
  set T₀ := det - (u₀ ⬝ᵥ det) • u₀; set T₁ := (1 / r₁ - 1) • det
  set T₂ := ((a₁ - 1) * (u₀ ⬝ᵥ det)) • u₀; set T₃ := (b₁ * ((et₁ + et₀) ⬝ᵥ det)) • u₁
  set Z₁ := (h⁻¹ * (1 / r₁ - 1 / r₀)) • et₀; set Z₂ := (a₁ * (u₀ ⬝ᵥ (et₁ - et₀))) • du
  set Z₃ := (a₁ * (du ⬝ᵥ et₁)) • u₁; set Z₄ := (h⁻¹ * (a₁ - a₀) * (u₀ ⬝ᵥ et₀)) • u₁
  set Z₅ := (a₀ * (u₀ ⬝ᵥ et₀)) • du; set Z₆ := (h⁻¹ * (b₁ - b₀) * vecSqNorm et₀) • u₁
  set Z₇ := (b₀ * vecSqNorm et₀) • du
  have hT₀ : vecNorm T₀ ≤ vecNorm det := vecNorm_tangential_le hu₀
  have hT₁ : vecNorm T₁ ≤ (1 / 3 : ℝ) * k ^ (3 / 4 : ℝ) * vecNorm det := by
    dsimp [T₁]; rw [vecNorm_smul]; exact mul_le_mul_of_nonneg_right hr₁_sub1 (vecNorm_nonneg _)
  have hT₂ : vecNorm T₂ ≤ (3 / 4 : ℝ) * k ^ (3 / 4 : ℝ) * vecNorm det := by
    dsimp [T₂]; rw [vecNorm_smul, hu₀, mul_one, abs_mul]
    exact mul_le_mul ha₁_sub1 (hdot_u₀ det) (abs_nonneg _) (by positivity)
  have hT₃ : vecNorm T₃ ≤ (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ) * vecNorm det := by
    dsimp [T₃]; rw [vecNorm_smul, hu₁, mul_one, abs_mul, abs_of_pos hb₁_pos]
    have hdot := (abs_dotProduct_le (et₁ + et₀) det).trans (mul_le_mul_of_nonneg_right
      ((vecNorm_add_le et₁ et₀).trans (show vecNorm et₁ + vecNorm et₀ ≤
        (1 / 2 : ℝ) * k ^ (3 / 4 : ℝ) by dsimp [et₀, et₁]; linarith)) (vecNorm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hdot hb₁_pos.le).trans
      ((mul_le_mul_of_nonneg_right hb₁_le
        (mul_nonneg (by positivity) (vecNorm_nonneg _))).trans_eq (one_mul _))
  have hZ₁ : vecNorm Z₁ ≤ 2 * vecNorm dv * vecNorm et₀ := by
    dsimp [Z₁]; rw [vecNorm_smul]; exact mul_le_mul_of_nonneg_right hrinv_diff (vecNorm_nonneg _)
  have hZ₂ : vecNorm Z₂ ≤ 2 * vecNorm du * (vecNorm et₁ + vecNorm et₀) := by
    dsimp [Z₂]; rw [vecNorm_smul, abs_mul, abs_of_pos ha₁_pos]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul ha₁_le ((hdot_u₀ _).trans
      (vecNorm_sub_le et₁ et₀)) (abs_nonneg _) (by positivity)) (vecNorm_nonneg _)).trans_eq
      (by ring)
  have hZ₃ : vecNorm Z₃ ≤ 2 * vecNorm du * vecNorm et₁ := by
    dsimp [Z₃]; rw [vecNorm_smul, hu₁, mul_one, abs_mul, abs_of_pos ha₁_pos]
    linarith [(mul_le_mul_of_nonneg_left (abs_dotProduct_le du et₁) ha₁_pos.le).trans
      (mul_le_mul_of_nonneg_right ha₁_le (mul_nonneg (vecNorm_nonneg du) (vecNorm_nonneg et₁)))]
  have hZ₄ : vecNorm Z₄ ≤ 5 * vecNorm dv * vecNorm et₀ := by
    dsimp [Z₄]; rw [vecNorm_smul, hu₁, mul_one, abs_mul]
    exact mul_le_mul ha_diff (hdot_u₀ et₀) (abs_nonneg _)
      (mul_nonneg (by norm_num) (vecNorm_nonneg _))
  have hZ₅ : vecNorm Z₅ ≤ 2 * vecNorm du * vecNorm et₀ := by
    dsimp [Z₅]; rw [vecNorm_smul, abs_mul, abs_of_pos ha₀_pos]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul ha₀_le (hdot_u₀ et₀) (abs_nonneg _)
      (by positivity)) (vecNorm_nonneg _)).trans_eq (by ring)
  have het₀_sq : vecSqNorm et₀ ≤ vecNorm et₀ := by
    rw [← vecNorm_sq, sq]; exact mul_le_of_le_one_left (vecNorm_nonneg _) het₀_le1
  have hZ₆ : vecNorm Z₆ ≤ 3 * vecNorm dv * vecNorm et₀ := by
    dsimp [Z₆]; rw [vecNorm_smul, hu₁, mul_one, abs_mul, abs_of_nonneg (vecSqNorm_nonneg _)]
    exact mul_le_mul hb_diff het₀_sq (vecSqNorm_nonneg _)
      (mul_nonneg (by norm_num) (vecNorm_nonneg _))
  have hZ₇ : vecNorm Z₇ ≤ vecNorm du * vecNorm et₀ := by
    dsimp [Z₇]; rw [vecNorm_smul, abs_mul, abs_of_pos (by dsimp [b₀]; positivity : 0 < b₀),
      abs_of_nonneg (vecSqNorm_nonneg _)]
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul hb₀_le het₀_sq (vecSqNorm_nonneg _)
      (by positivity)).trans_eq (one_mul _)) (vecNorm_nonneg _)).trans_eq (by ring)
  have hsub := vecNorm_sub_le; have hadd := vecNorm_add_le
  linarith [hadd (T₀ + T₁ - T₂ + T₃ + Z₁ - Z₂ - Z₃ - Z₄ - Z₅ + Z₆) Z₇,
    hadd (T₀ + T₁ - T₂ + T₃ + Z₁ - Z₂ - Z₃ - Z₄ - Z₅) Z₆,
    hsub (T₀ + T₁ - T₂ + T₃ + Z₁ - Z₂ - Z₃ - Z₄) Z₅,
    hsub (T₀ + T₁ - T₂ + T₃ + Z₁ - Z₂ - Z₃) Z₄, hsub (T₀ + T₁ - T₂ + T₃ + Z₁ - Z₂) Z₃,
    hsub (T₀ + T₁ - T₂ + T₃ + Z₁) Z₂, hadd (T₀ + T₁ - T₂ + T₃) Z₁,
    hadd (T₀ + T₁ - T₂) T₃, hsub (T₀ + T₁) T₂, hadd T₀ T₁,
    mul_nonneg hk34_nn (vecNorm_nonneg det)]

end PointwiseProjectionDiff

/-! ### 2. Directional and Full $H_h^1$ Projection Stability (`(lem 6-2-2)`, `(bound-3-1)`) -/

section ProjectionH1Stability

private lemma sq_add_le_young {η : ℝ} (hη : 0 < η) (A B : ℝ) :
    (A + B) ^ 2 ≤ (1 + η) * A ^ 2 + (1 + 1 / η) * B ^ 2 := by
  have hp : 0 ≤ η * ((1 + η) * A ^ 2 + (1 + 1 / η) * B ^ 2 - (A + B) ^ 2) :=
    (sq_nonneg (η * A - B)).trans_eq (by field_simp [hη.ne']; ring)
  linarith [nonneg_of_mul_nonneg_right hp hη]

private lemma sq_three_add_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

private lemma sum_shift_le_sum {N : ℕ} (P : Fin N × Fin N × Fin N → Prop) [DecidablePred P]
    (σ : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N)
    (hσ : ∀ p q, P p → P q → σ p = σ q → p = q)
    {g : Fin N × Fin N × Fin N → ℝ} (hg : ∀ q, 0 ≤ g q) :
    (∑ p : Fin N × Fin N × Fin N, if P p then g (σ p) else 0) ≤
      ∑ q : Fin N × Fin N × Fin N, g q := by
  let S := Finset.univ.filter P
  rw [show (∑ p : Fin N × Fin N × Fin N, if P p then g (σ p) else 0) = ∑ p ∈ S, g (σ p) by
      rw [← Finset.sum_filter],
    show ∑ p ∈ S, g (σ p) = ∑ q ∈ S.image σ, g q from (Finset.sum_image fun p hp q hq hpq ↦
      hσ p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq).symm]
  exact Finset.sum_le_univ_sum_of_nonneg hg

private lemma vecNorm_le_gradLinf_of_sq {N : ℕ} {h : ℝ} (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (v : Fin 3 → ℝ)
    (hv : vecSqNorm v ≤
      vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p)) :
    vecNorm v ≤ gridGradLinfNorm N h f := by
  have h1 : vecNorm v ≤ Real.sqrt
      (vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p)) := by
    rw [vecNorm_apply]; exact Real.sqrt_le_sqrt hv
  have h2 := NumericalAnalysis.abs_apply_le_gridLinftyNorm
    (fun q ↦ Real.sqrt (vecGradSq (vecFwdDiffX N h f q) (vecFwdDiffY N h f q)
      (vecFwdDiffZ N h f q))) p
  rw [abs_of_nonneg (Real.sqrt_nonneg _), ← gridGradLinfNorm_apply] at h2
  exact h1.trans h2

private lemma sum_sqNorm_mul_le_l4 {N : ℕ} {h : ℝ} (hh : 0 ≤ h) (d et : GridVec N) {M : ℝ}
    (hd : h ^ 3 * ∑ p, vecSqNorm (d p) ^ 2 ≤ M ^ 4) :
    h ^ 3 * ∑ p, vecSqNorm (d p) * vecSqNorm (et p) ≤ M ^ 2 * gridL4Norm N h et ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin N × Fin N × Fin N))
    (fun p ↦ vecSqNorm (d p)) (fun p ↦ vecSqNorm (et p))
  have hl4 : h ^ 3 * ∑ p, vecSqNorm (et p) ^ 2 = (gridL4Norm N h et ^ 2) ^ 2 := by
    rw [← gridL4Pow_apply, ← gridL4Norm_pow_four N hh et, show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  calc (h ^ 3 * ∑ p, vecSqNorm (d p) * vecSqNorm (et p)) ^ 2
      = (h ^ 3) ^ 2 * (∑ p, vecSqNorm (d p) * vecSqNorm (et p)) ^ 2 := by ring
    _ ≤ (h ^ 3) ^ 2 * ((∑ p, vecSqNorm (d p) ^ 2) * ∑ p, vecSqNorm (et p) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (h ^ 3 * ∑ p, vecSqNorm (d p) ^ 2) * (h ^ 3 * ∑ p, vecSqNorm (et p) ^ 2) := by ring
    _ ≤ M ^ 4 * (gridL4Norm N h et ^ 2) ^ 2 := by
        rw [hl4]; exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ = (M ^ 2 * gridL4Norm N h et ^ 2) ^ 2 := by ring

private lemma dir_diff_normSq_le {N : ℕ} {h k Cstar η : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hk1 : k ≤ 1) (hη : 0 < η)
    (P : Fin N × Fin N × Fin N → Prop) [DecidablePred P]
    (σ : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N)
    (hσ : ∀ p q, P p → P q → σ p = σ q → p = q)
    (um tilde_m : GridVec N) (fwd : GridVec N → GridVec N)
    (hum : ∀ p, vecNorm (um p) = 1) (hum_grad : gridGradLinfNorm N h um ≤ Cstar)
    (htm_l4 : gridGradL4Norm N h tilde_m ≤ Cstar + 1)
    (hr_bd : ∀ p, (3 / 4 : ℝ) ≤ vecNorm (tilde_m p) ∧ vecNorm (tilde_m p) ≤ (5 / 4 : ℝ) ∧
      |1 - vecNorm (tilde_m p)| ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) ∧ tilde_m p ≠ 0)
    (het_bd : ∀ p, vecNorm ((um - tilde_m) p) ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ))
    (hfwd : ∀ f p, fwd f p = if P p then h⁻¹ • (f (σ p) - f p) else 0)
    (hfwd_sq : ∀ f p, vecSqNorm (fwd f p) ≤
      vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p)) :
    let e := um - projUnitSphere tilde_m
    let et := um - tilde_m
    gridNormSq N h (fwd e) ≤
      (1 + η) * (1 + 2 * k ^ (3 / 4 : ℝ)) ^ 2 * gridNormSq N h (fwd et) +
        (1 + 1 / η) * (123 * Cstar ^ 2 * gridNormSq N h et +
          300 * (Cstar + 1) ^ 2 * gridL4Norm N h et ^ 2) := by
  intro e et
  set d_e := fwd e; set d_et := fwd et; set d_u := fwd um; set d_v := fwd tilde_m
  have hdu_bd : ∀ p, vecNorm (d_u p) ≤ Cstar := fun p ↦
    (vecNorm_le_gradLinf_of_sq um p _ (hfwd_sq um p)).trans hum_grad
  have hpt : ∀ p : Fin N × Fin N × Fin N,
      vecSqNorm (d_e p) ≤
        (1 + η) * (1 + 2 * k ^ (3 / 4 : ℝ)) ^ 2 * vecSqNorm (d_et p) +
          (1 + 1 / η) * 3 * (25 * Cstar ^ 2 * vecSqNorm (et p) +
            (if P p then 16 * Cstar ^ 2 * vecSqNorm (et (σ p)) else 0) +
            100 * vecSqNorm (d_v p) * vecSqNorm (et p)) := fun p ↦ by
    by_cases hp : P p
    · have hp_e : d_e p = h⁻¹ • ((um (σ p) - (1 / vecNorm (tilde_m (σ p))) • tilde_m (σ p)) -
          (um p - (1 / vecNorm (tilde_m p)) • tilde_m p)) := by
        dsimp [d_e, e]; rw [hfwd]; split_ifs; simp only [Pi.sub_apply, projUnitSphere_apply]
      have hp_et : d_et p = h⁻¹ • ((um (σ p) - tilde_m (σ p)) - (um p - tilde_m p)) := by
        dsimp [d_et, et]; rw [hfwd]; split_ifs; simp only [Pi.sub_apply]
      have hp_u : d_u p = h⁻¹ • (um (σ p) - um p) := by dsimp [d_u]; rw [hfwd]; split_ifs; rfl
      have hp_v : d_v p = h⁻¹ • (tilde_m (σ p) - tilde_m p) := by
        dsimp [d_v]; rw [hfwd]; split_ifs; rfl
      have hnorm := pointwise_proj_diff_norm_le hh hk hk1 (hum p) (hum (σ p))
        (hr_bd p).2.2.2 (hr_bd (σ p)).2.2.2 (hr_bd p).1 (hr_bd p).2.1
        (hr_bd (σ p)).1 (hr_bd (σ p)).2.1 (hr_bd (σ p)).2.2.1 (het_bd p) (het_bd (σ p))
      dsimp only at hnorm; rw [← hp_e, ← hp_et, ← hp_u, ← hp_v] at hnorm
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdu_bd p)
        (by norm_num : (0 : ℝ) ≤ 5)) (vecNorm_nonneg (et p))
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdu_bd p)
        (by norm_num : (0 : ℝ) ≤ 4)) (vecNorm_nonneg (et (σ p)))
      have hnorm' : vecNorm (d_e p) ≤ (1 + 2 * k ^ (3 / 4 : ℝ)) * vecNorm (d_et p) +
          (5 * Cstar * vecNorm (et p) + 4 * Cstar * vecNorm (et (σ p)) +
            10 * vecNorm (d_v p) * vecNorm (et p)) := by
        dsimp only [et] at h1 h2 ⊢; simp only [Pi.sub_apply] at h1 h2 ⊢; linarith
      have hsq : vecSqNorm (d_e p) ≤ ((1 + 2 * k ^ (3 / 4 : ℝ)) * vecNorm (d_et p) +
          (5 * Cstar * vecNorm (et p) + 4 * Cstar * vecNorm (et (σ p)) +
            10 * vecNorm (d_v p) * vecNorm (et p))) ^ 2 := by
        rw [← vecNorm_sq]; exact pow_le_pow_left₀ (vecNorm_nonneg _) hnorm' 2
      have hy := sq_add_le_young hη ((1 + 2 * k ^ (3 / 4 : ℝ)) * vecNorm (d_et p))
        (5 * Cstar * vecNorm (et p) + 4 * Cstar * vecNorm (et (σ p)) +
          10 * vecNorm (d_v p) * vecNorm (et p))
      rw [mul_pow, vecNorm_sq] at hy
      have h3 := sq_three_add_le (5 * Cstar * vecNorm (et p)) (4 * Cstar * vecNorm (et (σ p)))
        (10 * vecNorm (d_v p) * vecNorm (et p))
      rw [mul_pow, mul_pow, vecNorm_sq, mul_pow, mul_pow, vecNorm_sq, mul_pow, mul_pow,
        vecNorm_sq, vecNorm_sq] at h3
      have h3' : (5 * Cstar * vecNorm (et p) + 4 * Cstar * vecNorm (et (σ p)) +
          10 * vecNorm (d_v p) * vecNorm (et p)) ^ 2 ≤
          3 * (25 * Cstar ^ 2 * vecSqNorm (et p) +
            (if P p then 16 * Cstar ^ 2 * vecSqNorm (et (σ p)) else 0) +
            100 * vecSqNorm (d_v p) * vecSqNorm (et p)) := by split_ifs; linarith
      linarith [mul_le_mul_of_nonneg_left h3' (by positivity : 0 ≤ 1 + 1 / η)]
    · dsimp [d_e]; rw [hfwd]; split_ifs; rw [vecSqNorm_zero]
      have h1 : 0 ≤ (1 + η) * (1 + 2 * k ^ (3 / 4 : ℝ)) ^ 2 * vecSqNorm (d_et p) :=
        mul_nonneg (by positivity) (vecSqNorm_nonneg _)
      have hv1 := vecSqNorm_nonneg (d_v p); have hv2 := vecSqNorm_nonneg (et p)
      linarith [show 0 ≤ (1 + 1 / η) * 3 * (25 * Cstar ^ 2 * vecSqNorm (et p) + 0 +
        100 * vecSqNorm (d_v p) * vecSqNorm (et p)) by positivity]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun p _ ↦ hpt p
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [show (∑ p : Fin N × Fin N × Fin N,
      if P p then 16 * Cstar ^ 2 * vecSqNorm (et (σ p)) else 0) =
      16 * Cstar ^ 2 * ∑ p, if P p then vecSqNorm (et (σ p)) else 0 by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring,
    show (∑ p : Fin N × Fin N × Fin N, 100 * vecSqNorm (d_v p) * vecSqNorm (et p)) =
      100 * ∑ p, vecSqNorm (d_v p) * vecSqNorm (et p) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring] at hs
  have h16 := mul_le_mul_of_nonneg_left
    (sum_shift_le_sum P σ hσ (fun q ↦ vecSqNorm_nonneg (et q)))
    (by positivity : 0 ≤ 16 * Cstar ^ 2)
  have hpos : 0 ≤ (1 + 1 / η) * 3 := by positivity
  have hsum' : ∑ p, vecSqNorm (d_e p) ≤
      (1 + η) * (1 + 2 * k ^ (3 / 4 : ℝ)) ^ 2 * (∑ p, vecSqNorm (d_et p)) +
        (1 + 1 / η) * (123 * Cstar ^ 2 * (∑ p, vecSqNorm (et p)) +
          300 * (∑ p, vecSqNorm (d_v p) * vecSqNorm (et p))) := by nlinarith [h16]
  have hmul := mul_le_mul_of_nonneg_left hsum' (pow_nonneg hh.le 3)
  rw [← gridNormSq_apply] at hmul
  have hpow4 : h ^ 3 * ∑ p, vecSqNorm (d_v p) ^ 2 ≤ (Cstar + 1) ^ 4 := by
    have hmul4 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun p _ ↦
      pow_le_pow_left₀ (vecSqNorm_nonneg _) (hfwd_sq tilde_m p) 2) (pow_nonneg hh.le 3)
    rw [← gridGradL4Pow_apply, ← gridGradL4Norm_pow_four N hh.le tilde_m] at hmul4
    exact hmul4.trans (pow_le_pow_left₀ (gridGradL4Norm_nonneg N hh.le tilde_m) htm_l4 4)
  have hcs := mul_le_mul_of_nonneg_left (sum_sqNorm_mul_le_l4 hh.le d_v et hpow4)
    (by positivity : 0 ≤ (1 + 1 / η) * 300)
  rw [show h ^ 3 * ((1 + η) * (1 + 2 * k ^ (3 / 4 : ℝ)) ^ 2 * ∑ p, vecSqNorm (d_et p) +
      (1 + 1 / η) * (123 * Cstar ^ 2 * ∑ p, vecSqNorm (et p) +
        300 * ∑ p, vecSqNorm (d_v p) * vecSqNorm (et p))) =
      (1 + η) * (1 + 2 * k ^ (3 / 4 : ℝ)) ^ 2 * (h ^ 3 * ∑ p, vecSqNorm (d_et p)) +
        (1 + 1 / η) * (123 * Cstar ^ 2 * (h ^ 3 * ∑ p, vecSqNorm (et p))) +
        (1 + 1 / η) * 300 * (h ^ 3 * ∑ p, vecSqNorm (d_v p) * vecSqNorm (et p)) by ring] at hmul
  rw [gridNormSq_apply (f := d_et), gridNormSq_apply (f := et)]; linarith

/-- Sharp $H_h^1$ projection stability inequality `(lem 6-2-2)` (second inequality of
`lem 6-0`): for every `C₂ > 0`, `Cstar ≥ 0`, and `δ > 0`, there exist `k₀ > 0` and `Cδ > 0`
such that for all `N > 0` and `0 < k ≤ min k₀ (C₂ / N)`, under the a-priori bounds on
`um - tilde_m` and `‖∇_h um‖_∞ ≤ Cstar`,
`‖∇_h (um - projUnitSphere tilde_m)‖_2^2 ≤ (1 + δ) ‖∇_h tilde_e‖_2^2 + Cδ ‖tilde_e‖_2^2`. -/
theorem exists_proj_h1_stability {C₂ Cstar δ : ℝ} (hC₂ : 0 < C₂) (hCstar : 0 ≤ Cstar)
    (hδ : 0 < δ) :
    ∃ k₀ > 0, ∃ Cδ > 0, ∀ (N : ℕ), 0 < N → ∀ {k : ℝ}, 0 < k → k ≤ k₀ →
      k ≤ C₂ * (1 / (N : ℝ)) →
      ∀ (um tilde_m : GridVec N),
        (∀ p, vecNorm (um p) = 1) →
        gridGradLinfNorm N (1 / (N : ℝ)) um ≤ Cstar →
        gridL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ 2 * k ^ (15 / 8 : ℝ) →
        gridGradL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) →
        let h : ℝ := 1 / (N : ℝ)
        let e := um - projUnitSphere tilde_m
        let tilde_e := um - tilde_m
        gridGradNormSq N h e ≤
          (1 + δ) * gridGradNormSq N h tilde_e + Cδ * gridNormSq N h tilde_e := by
  let c₂ : ℝ := (1 / (540 * Real.sqrt C₂)) ^ 8; let c₃ : ℝ := (2 / C₂ ^ (3 / 4 : ℝ)) ^ 8
  let r₀ : ℝ := δ / (24 + 6 * δ); let c₄ : ℝ := r₀ ^ 2
  let k₀ : ℝ := min (min 1 c₂) (min c₃ c₄)
  have hk₀_pos : 0 < k₀ := lt_min (lt_min zero_lt_one (by dsimp [c₂]; positivity))
    (lt_min (by dsimp [c₃]; positivity) (by dsimp [c₄, r₀]; positivity))
  let η : ℝ := δ / 4; let M_sob : ℝ := 900 * (1 + 1 / η) * (Cstar + 1) ^ 2
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hM_pos : 0 < M_sob := by dsimp [M_sob]; positivity
  let ε : ℝ := (δ / 2) / M_sob
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let Cδ : ℝ := 3 * (1 + 1 / η) * 123 * Cstar ^ 2 +
    M_sob * (2 * (48 : ℝ) ^ 2 + (48 : ℝ) ^ 8 / ε ^ 3) + 1
  refine ⟨k₀, hk₀_pos, Cδ, by dsimp [Cδ]; positivity, ?_⟩
  intro N hN k hk_pos hk_le hk_C₂ um tilde_m hum hum_grad hl2 hgrad h e tilde_e
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos zero_lt_one hN_pos
  have hk_le1 : k ≤ 1 := hk_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hk_c₂ : k ≤ c₂ := hk_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hk_c₃ : k ≤ c₃ := hk_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hk_c₄ : k ≤ c₄ := hk_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hk_small : 540 * Real.sqrt C₂ * k ^ (1 / 8 : ℝ) ≤ 1 := by
    have hden : 0 < 540 * Real.sqrt C₂ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hC₂)
    have hr := Real.rpow_le_rpow hk_pos.le hk_c₂ (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [show c₂ ^ (1 / 8 : ℝ) = 1 / (540 * Real.sqrt C₂) by
      dsimp only [c₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num] at hr
    exact (mul_le_mul_of_nonneg_left hr hden.le).trans_eq (mul_one_div_cancel hden.ne')
  have hk_small4 : C₂ ^ (3 / 4 : ℝ) * k ^ (1 / 8 : ℝ) ≤ 2 := by
    have hr := Real.rpow_le_rpow hk_pos.le hk_c₃ (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [show c₃ ^ (1 / 8 : ℝ) = 2 / C₂ ^ (3 / 4 : ℝ) by
      dsimp only [c₃]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num] at hr
    have hC2_pos : 0 < C₂ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hC₂ _
    exact (mul_le_mul_of_nonneg_left hr hC2_pos.le).trans_eq (mul_div_cancel₀ 2 hC2_pos.ne')
  have hinf := proj_apriori_linf_bound N hN hC₂ hk_pos hk_le1 hk_small hk_C₂ hl2 hgrad
  have hNh : (N : ℝ) * h ≤ 1 := by dsimp only [h]; rw [mul_one_div_cancel hN_pos.ne']
  have hum_l4 := (gridGradL4Norm_le_gridGradLinfNorm N hN hh_pos.le hNh um).trans hum_grad
  have htm_l4 := gridGradL4Norm_tilde_m_le N hN hC₂ hk_pos hk_le1 hk_small4 hk_C₂ hum_l4 hgrad
  have hr_bd : ∀ p, (3 / 4 : ℝ) ≤ vecNorm (tilde_m p) ∧ vecNorm (tilde_m p) ≤ (5 / 4 : ℝ) ∧
      |1 - vecNorm (tilde_m p)| ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) ∧ tilde_m p ≠ 0 := fun p ↦ by
    have hpt := vecNorm_sub_one_le_of_linf hk_pos hk_le1 hum hinf p
    exact ⟨hpt.2.1, hpt.2.2.1, hpt.1, hpt.2.2.2⟩
  have het_bd : ∀ p, vecNorm (tilde_e p) ≤ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) := fun p ↦
    (vecNorm_le_gridLinfNorm tilde_e p).trans hinf
  let PX : Fin N × Fin N × Fin N → Prop := fun p ↦ p.1.1 + 1 < N
  let σX : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N :=
    fun p ↦ if hi : p.1.1 + 1 < N then (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2) else p
  have hσX : ∀ p q, PX p → PX q → σX p = σX q → p = q := fun p q hp hq hpq ↦ by
    dsimp [σX] at hpq; rw [dite_eq_left hp, dite_eq_left hq] at hpq
    exact Prod.ext (Fin.ext (by have h := congrArg (·.1.1) hpq; dsimp at h; omega))
      (Prod.ext (congrArg (·.2.1) hpq) (congrArg (·.2.2) hpq))
  have hfwdX : ∀ (f : GridVec N) p, vecFwdDiffX N h f p =
      if PX p then h⁻¹ • (f (σX p) - f p) else 0 := fun f p ↦ by
    ext a; rw [vecFwdDiffX_apply]; split_ifs with hp <;> [simp [σX, hp, div_eq_inv_mul]; rfl]
  have hx := dir_diff_normSq_le hh_pos hk_pos hk_le1 hη_pos PX σX hσX um tilde_m
    (vecFwdDiffX N h) hum hum_grad htm_l4 hr_bd het_bd hfwdX fun f p ↦ by
      rw [vecGradSq_apply]; linarith [vecSqNorm_nonneg (vecFwdDiffY N h f p),
        vecSqNorm_nonneg (vecFwdDiffZ N h f p)]
  let PY : Fin N × Fin N × Fin N → Prop := fun p ↦ p.2.1.1 + 1 < N
  let σY : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N :=
    fun p ↦ if hj : p.2.1.1 + 1 < N then (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2) else p
  have hσY : ∀ p q, PY p → PY q → σY p = σY q → p = q := fun p q hp hq hpq ↦ by
    dsimp [σY] at hpq; rw [dite_eq_left hp, dite_eq_left hq] at hpq
    exact Prod.ext (congrArg (·.1) hpq) (Prod.ext
      (Fin.ext (by have h := congrArg (·.2.1.1) hpq; dsimp at h; omega)) (congrArg (·.2.2) hpq))
  have hfwdY : ∀ (f : GridVec N) p, vecFwdDiffY N h f p =
      if PY p then h⁻¹ • (f (σY p) - f p) else 0 := fun f p ↦ by
    ext a; rw [vecFwdDiffY_apply]; split_ifs with hp <;> [simp [σY, hp, div_eq_inv_mul]; rfl]
  have hy := dir_diff_normSq_le hh_pos hk_pos hk_le1 hη_pos PY σY hσY um tilde_m
    (vecFwdDiffY N h) hum hum_grad htm_l4 hr_bd het_bd hfwdY fun f p ↦ by
      rw [vecGradSq_apply]; linarith [vecSqNorm_nonneg (vecFwdDiffX N h f p),
        vecSqNorm_nonneg (vecFwdDiffZ N h f p)]
  let PZ : Fin N × Fin N × Fin N → Prop := fun p ↦ p.2.2.1 + 1 < N
  let σZ : Fin N × Fin N × Fin N → Fin N × Fin N × Fin N :=
    fun p ↦ if hk : p.2.2.1 + 1 < N then (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩) else p
  have hσZ : ∀ p q, PZ p → PZ q → σZ p = σZ q → p = q := fun p q hp hq hpq ↦ by
    dsimp [σZ] at hpq; rw [dite_eq_left hp, dite_eq_left hq] at hpq
    exact Prod.ext (congrArg (·.1) hpq) (Prod.ext (congrArg (·.2.1) hpq)
      (Fin.ext (by have h := congrArg (·.2.2.1) hpq; dsimp at h; omega)))
  have hfwdZ : ∀ (f : GridVec N) p, vecFwdDiffZ N h f p =
      if PZ p then h⁻¹ • (f (σZ p) - f p) else 0 := fun f p ↦ by
    ext a; rw [vecFwdDiffZ_apply]; split_ifs with hp <;> [simp [σZ, hp, div_eq_inv_mul]; rfl]
  have hz := dir_diff_normSq_le hh_pos hk_pos hk_le1 hη_pos PZ σZ hσZ um tilde_m
    (vecFwdDiffZ N h) hum hum_grad htm_l4 hr_bd het_bd hfwdZ fun f p ↦ by
      rw [vecGradSq_apply]; linarith [vecSqNorm_nonneg (vecFwdDiffX N h f p),
        vecSqNorm_nonneg (vecFwdDiffY N h f p)]
  have hu_le : 2 * k ^ (3 / 4 : ℝ) ≤ δ / (12 + 3 * δ) := by
    have hk34_12 :=
      Real.rpow_le_rpow_of_exponent_ge hk_pos hk_le1 (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    have hsqrt : k ^ (1 / 2 : ℝ) ≤ r₀ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]; exact ⟨by dsimp [r₀]; positivity, hk_c₄⟩
    have hr0_eq : 2 * r₀ = δ / (12 + 3 * δ) := by
      dsimp [r₀]; field_simp [show 12 + 3 * δ ≠ 0 by positivity]; ring
    linarith
  have hlead_bd : (1 + η) * (1 + 2 * k ^ (3 / 4 : ℝ)) ^ 2 ≤ 1 + δ / 2 := by
    set u := 2 * k ^ (3 / 4 : ℝ)
    have hu_nn : 0 ≤ u := mul_nonneg (by norm_num) (Real.rpow_nonneg hk_pos.le _)
    have hu_lt1 : u ≤ 1 := hu_le.trans (by rw [div_le_one (by positivity)]; linarith)
    have hmul : (1 + η) * (1 + u) ^ 2 ≤ (1 + η) * (1 + 3 * u) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3u : 3 * (1 + η) * u ≤ δ / 4 :=
      (mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq
        (by dsimp [η]; field_simp [show 12 + 3 * δ ≠ 0 by positivity]; ring)
    dsimp [η] at hmul h3u ⊢; linarith
  have hgrad_sum : gridGradNormSq N h e ≤
      (1 + δ / 2) * gridGradNormSq N h tilde_e +
        3 * (1 + 1 / η) * 123 * Cstar ^ 2 * gridNormSq N h tilde_e +
        M_sob * gridL4Norm N h tilde_e ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hlead_bd (gridGradNormSq_nonneg N hh_pos.le tilde_e)
    dsimp only [tilde_e] at h1 ⊢; simp_rw [gridGradNormSq_eq_sum_diff] at h1 ⊢
    dsimp only at hx hy hz; dsimp [M_sob]; linarith
  have hsob := mul_le_mul_of_nonneg_left (gridL4Norm_sq_le_young N hN hε_pos tilde_e) hM_pos.le
  rw [mul_add, ← mul_assoc, ← mul_assoc,
    show M_sob * ε = δ / 2 by dsimp [ε]; field_simp [hM_pos.ne']] at hsob
  have hC_le : 3 * (1 + 1 / η) * 123 * Cstar ^ 2 * gridNormSq N h tilde_e +
      M_sob * (2 * (48 : ℝ) ^ 2 + (48 : ℝ) ^ 8 / ε ^ 3) * gridNormSq N h tilde_e ≤
      Cδ * gridNormSq N h tilde_e := by
    dsimp [Cδ]; linarith [gridNormSq_nonneg N hh_pos.le tilde_e]
  linarith

/-- Square-root `gridGradL2Norm` form of `(lem 6-2-2)` (`(bound-3-1)`):
`‖∇_h (um - projUnitSphere tilde_m)‖_2 ≤ (1 + δ) ‖∇_h (um - tilde_m)‖_2 + Cδ ‖um - tilde_m‖_2`. -/
theorem exists_proj_h1_l2_norm_stability {C₂ Cstar δ : ℝ} (hC₂ : 0 < C₂) (hCstar : 0 ≤ Cstar)
    (hδ : 0 < δ) :
    ∃ k₀ > 0, ∃ Cδ > 0, ∀ (N : ℕ), 0 < N → ∀ {k : ℝ}, 0 < k → k ≤ k₀ →
      k ≤ C₂ * (1 / (N : ℝ)) →
      ∀ (um tilde_m : GridVec N),
        (∀ p, vecNorm (um p) = 1) →
        gridGradLinfNorm N (1 / (N : ℝ)) um ≤ Cstar →
        gridL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ 2 * k ^ (15 / 8 : ℝ) →
        gridGradL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) →
        let h : ℝ := 1 / (N : ℝ)
        let e := um - projUnitSphere tilde_m
        let tilde_e := um - tilde_m
        gridGradL2Norm N h e ≤
          (1 + δ) * gridGradL2Norm N h tilde_e + Cδ * gridL2Norm N h tilde_e := by
  obtain ⟨k₀, hk₀, Cδ', hCδ', hstab⟩ :=
    exists_proj_h1_stability hC₂ hCstar (by positivity : 0 < 2 * δ + δ ^ 2)
  refine ⟨k₀, hk₀, Real.sqrt Cδ', Real.sqrt_pos.mpr hCδ', ?_⟩
  intro N hN k hk_pos hk_le hk_C₂ um tilde_m hum hum_grad hl2 hgrad h e tilde_e
  have hh_nn : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg N)
  have hsq_le := hstab N hN hk_pos hk_le hk_C₂ um tilde_m hum hum_grad hl2 hgrad
  dsimp only at hsq_le
  have ha := gridGradL2Norm_nonneg N h tilde_e; have hb := gridL2Norm_nonneg N h tilde_e
  have hcross : 0 ≤ 2 * ((1 + δ) * gridGradL2Norm N h tilde_e) *
      (Real.sqrt Cδ' * gridL2Norm N h tilde_e) := by positivity
  have hpow : gridGradL2Norm N h e ^ 2 ≤
      ((1 + δ) * gridGradL2Norm N h tilde_e + Real.sqrt Cδ' * gridL2Norm N h tilde_e) ^ 2 := by
    rw [gridGradL2Norm_sq N hh_nn, add_sq, mul_pow, mul_pow, gridGradL2Norm_sq N hh_nn,
      gridL2Norm_sq N hh_nn, Real.sq_sqrt hCδ'.le,
      ← show 1 + (2 * δ + δ ^ 2) = (1 + δ) ^ 2 by ring]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hpow

/-- Specific `δ = 1 / 4` form of `exists_proj_h1_l2_norm_stability` matching `(bound-3-1)`:
`‖∇_h e‖_2 ≤ (5 / 4) ‖∇_h tilde_e‖_2 + C ‖tilde_e‖_2`. -/
theorem exists_proj_h1_l2_norm_five_quarters {C₂ Cstar : ℝ} (hC₂ : 0 < C₂) (hCstar : 0 ≤ Cstar) :
    ∃ k₀ > 0, ∃ C > 0, ∀ (N : ℕ), 0 < N → ∀ {k : ℝ}, 0 < k → k ≤ k₀ →
      k ≤ C₂ * (1 / (N : ℝ)) →
      ∀ (um tilde_m : GridVec N),
        (∀ p, vecNorm (um p) = 1) →
        gridGradLinfNorm N (1 / (N : ℝ)) um ≤ Cstar →
        gridL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ 2 * k ^ (15 / 8 : ℝ) →
        gridGradL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) →
        let h : ℝ := 1 / (N : ℝ)
        let e := um - projUnitSphere tilde_m
        let tilde_e := um - tilde_m
        gridGradL2Norm N h e ≤
          (5 / 4 : ℝ) * gridGradL2Norm N h tilde_e + C * gridL2Norm N h tilde_e := by
  obtain ⟨k₀, hk₀, C, hC, hstab⟩ :=
    exists_proj_h1_l2_norm_stability hC₂ hCstar (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨k₀, hk₀, C, hC, fun N hN k hk_pos hk_le hk_C₂ um tilde_m hum hum_grad hl2 hgrad ↦ by
    simpa only [show (1 + (1 / 4 : ℝ)) = 5 / 4 by norm_num] using
      hstab N hN hk_pos hk_le hk_C₂ um tilde_m hum hum_grad hl2 hgrad⟩

end ProjectionH1Stability

/-! ### 3. Joint Non-Vacuity Witness -/

section NonVacuity

private lemma vecSqNorm_triple (x y z : ℝ) :
    vecSqNorm ![x, y, z] = x ^ 2 + y ^ 2 + z ^ 2 := by rw [vecSqNorm_eq_sum]; rfl

private lemma gridNormSq_pos_of_component {N : ℕ} {h : ℝ} (hh : 0 < h) {f : GridVec N}
    (p : Fin N × Fin N × Fin N) (a : Fin 3) (ha : f p a ≠ 0) :
    0 < gridNormSq N h f := by
  rw [gridNormSq_apply]
  refine mul_pos (pow_pos hh 3) (lt_of_lt_of_le (sq_pos_iff.mpr ha) ?_)
  have hcomp : f p a ^ 2 ≤ vecSqNorm (f p) := by
    rw [vecSqNorm_eq_sum]
    fin_cases a <;> dsimp <;> nlinarith [sq_nonneg (f p 0), sq_nonneg (f p 1), sq_nonneg (f p 2)]
  exact hcomp.trans (Finset.single_le_sum (fun q _ ↦ vecSqNorm_nonneg _) (Finset.mem_univ p))

private lemma gridGradNormSq_pos_of_fwdX {N : ℕ} {h : ℝ} (hh : 0 < h) {f : GridVec N}
    (p : Fin N × Fin N × Fin N) (a : Fin 3) (ha : vecFwdDiffX N h f p a ≠ 0) :
    0 < gridGradNormSq N h f := by
  rw [gridGradNormSq_eq_sum_diff]; linarith [gridNormSq_pos_of_component hh p a ha,
    gridNormSq_nonneg N hh.le (vecFwdDiffY N h f),
    gridNormSq_nonneg N hh.le (vecFwdDiffZ N h f)]

private lemma gridNormSq_le_pt {N : ℕ} (hN : 0 < N) {f : GridVec N} {B : ℝ}
    (hf : ∀ p, vecSqNorm (f p) ≤ B) :
    gridNormSq N (1 / (N : ℝ)) f ≤ B := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [gridNormSq_apply]
  calc (1 / (N : ℝ)) ^ 3 * ∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p)
      ≤ (1 / (N : ℝ)) ^ 3 * ∑ _p : Fin N × Fin N × Fin N, B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hf p) (by positivity)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hN_pos.ne']

/-- Joint non-vacuity witness for `exists_proj_h1_stability`, `exists_proj_h1_l2_norm_stability`,
and `exists_proj_h1_l2_norm_five_quarters`: with `C₂ = 1` and `Cstar = 2`, for every `k₀ > 0`
there exist `N ≥ 2`, `0 < k ≤ min k₀ (C₂ / N)`, unit-sphere grid field `um` (`‖∇_h um‖_2 > 0`,
`‖∇_h um‖_∞ ≤ Cstar`), and non-constant `tilde_m` satisfying all a-priori bounds with strictly
positive `‖tilde_e‖_2^2`, `‖∇_h tilde_e‖_2^2`, `‖e‖_2^2`, and `‖∇_h e‖_2^2`. -/
theorem proj_h1_stability_nonvacuity_witness :
    ∃ (C₂ Cstar : ℝ), 0 < C₂ ∧ 0 ≤ Cstar ∧
      ∀ {k₀ : ℝ}, 0 < k₀ →
        ∃ (N : ℕ) (k : ℝ) (um tilde_m : GridVec N),
          2 ≤ N ∧ 0 < k ∧ k ≤ k₀ ∧ k ≤ C₂ * (1 / (N : ℝ)) ∧
          (∀ p, vecNorm (um p) = 1) ∧
          gridGradLinfNorm N (1 / (N : ℝ)) um ≤ Cstar ∧
          gridL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ 2 * k ^ (15 / 8 : ℝ) ∧
          gridGradL2Norm N (1 / (N : ℝ)) (um - tilde_m) ≤ (1 / 2 : ℝ) * k ^ (11 / 8 : ℝ) ∧
          0 < gridGradNormSq N (1 / (N : ℝ)) um ∧
          0 < gridNormSq N (1 / (N : ℝ)) (um - tilde_m) ∧
          0 < gridGradNormSq N (1 / (N : ℝ)) (um - tilde_m) ∧
          0 < gridNormSq N (1 / (N : ℝ)) (um - projUnitSphere tilde_m) ∧
          0 < gridGradNormSq N (1 / (N : ℝ)) (um - projUnitSphere tilde_m) := by
  refine ⟨1, 2, zero_lt_one, by norm_num, ?_⟩
  intro k₀ hk₀
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (2 : ℝ) (1 / min k₀ 1))
  have hN2 : 2 ≤ N := by exact_mod_cast ((le_max_left _ _).trans_lt hN_gt).le
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ := 1 / (N : ℝ); have hh_pos : 0 < h := div_pos zero_lt_one hN_pos
  have hk_min : h ≤ min k₀ 1 := by
    have hgt : 1 / min k₀ 1 < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
    rw [div_lt_iff₀ (lt_min hk₀ zero_lt_one)] at hgt
    dsimp [h]; rw [div_le_iff₀ hN_pos]; linarith
  have hk_le_k₀ : h ≤ k₀ := hk_min.trans (min_le_left _ _)
  have hk_le1 : h ≤ 1 := hk_min.trans (min_le_right _ _)
  let ε₀ : ℝ := (1 / 2 : ℝ) * h ^ (15 / 8 : ℝ)
  have hε₀_pos : 0 < ε₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hh_pos _)
  let t : Fin N × Fin N × Fin N → ℝ := fun p ↦ (p.1.1 : ℝ) * h
  have ht_bd : ∀ p, 0 ≤ t p ∧ t p ≤ 1 := fun p ↦ ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le, by
    dsimp [t, h]; rw [mul_one_div, div_le_one hN_pos]; exact_mod_cast p.1.2.le⟩
  let um : GridVec N := fun p ↦ ![(1 - t p ^ 2) / (1 + t p ^ 2), (2 * t p) / (1 + t p ^ 2), 0]
  let tilde_m : GridVec N := fun p ↦ um p - ![0, 0, ε₀ * t p]
  have hum : ∀ p, vecNorm (um p) = 1 := fun p ↦ by
    rw [vecNorm_apply]; dsimp [um]; rw [vecSqNorm_triple]
    rw [show ((1 - t p ^ 2) / (1 + t p ^ 2)) ^ 2 + (2 * t p / (1 + t p ^ 2)) ^ 2 + 0 ^ 2 = 1 by
      field_simp [show 1 + t p ^ 2 ≠ 0 by positivity]; ring, Real.sqrt_one]
  have hum_grad : gridGradLinfNorm N h um ≤ 2 := by
    rw [gridGradLinfNorm_apply, NumericalAnalysis.gridLinftyNorm_le_iff (by norm_num)]
    intro p; rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    rw [vecGradSq_apply, show vecFwdDiffY N h um p = 0 from by
        ext a; rw [vecFwdDiffY_apply]; split_ifs <;> simp [um, t],
      show vecFwdDiffZ N h um p = 0 from by
        ext a; rw [vecFwdDiffZ_apply]; split_ifs <;> simp [um, t],
      vecSqNorm_zero, add_zero, add_zero]
    by_cases hi : p.1.1 + 1 < N
    · set q : Fin N × Fin N × Fin N := (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2)
      have htd : t q = t p + h := by dsimp [q, t]; push_cast; ring
      have hd0 : 1 + t p ^ 2 ≠ 0 := by positivity
      have hd1 : 1 + t q ^ 2 ≠ 0 := by positivity
      have hdx_eq : vecFwdDiffX N h um p =
          ![-2 * (t q + t p) / ((1 + t q ^ 2) * (1 + t p ^ 2)),
            2 * (1 - t q * t p) / ((1 + t q ^ 2) * (1 + t p ^ 2)), 0] := by
        ext a; rw [vecFwdDiffX_apply, dite_eq_left hi]; fin_cases a <;> dsimp [um]
        · field_simp [hh_pos.ne', hd0, hd1]; rw [htd]; ring
        · field_simp [hh_pos.ne', hd0, hd1]; rw [htd]; ring
        · simp
      rw [hdx_eq, vecSqNorm_triple,
        show (-2 * (t q + t p) / ((1 + t q ^ 2) * (1 + t p ^ 2))) ^ 2 +
          (2 * (1 - t q * t p) / ((1 + t q ^ 2) * (1 + t p ^ 2))) ^ 2 + 0 ^ 2 =
          4 / ((1 + t q ^ 2) * (1 + t p ^ 2)) by field_simp [hd0, hd1]; ring,
        div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (t p), sq_nonneg (t q)]
    · rw [show vecFwdDiffX N h um p = 0 from by
        ext a; rw [vecFwdDiffX_apply, dite_eq_right hi]; rfl, vecSqNorm_zero]; norm_num
  have het_eq : um - tilde_m = fun p ↦ ![0, 0, ε₀ * t p] := by
    ext p a; simp only [Pi.sub_apply, tilde_m]; ring
  have hl2 : gridL2Norm N h (um - tilde_m) ≤ 2 * h ^ (15 / 8 : ℝ) := by
    have hsq : gridNormSq N h (um - tilde_m) ≤ ε₀ ^ 2 := by
      rw [het_eq]; refine gridNormSq_le_pt hN fun p ↦ ?_; rw [vecSqNorm_triple]
      have ht1 : t p ^ 2 ≤ 1 := by nlinarith [(ht_bd p).1, (ht_bd p).2]
      nlinarith [sq_nonneg ε₀]
    rw [gridL2Norm_apply, Real.sqrt_le_iff]
    exact ⟨by positivity, hsq.trans (pow_le_pow_left₀ hε₀_pos.le (by
      dsimp [ε₀]; linarith [Real.rpow_nonneg hh_pos.le (15 / 8 : ℝ)]) 2)⟩
  have hgrad : gridGradL2Norm N h (um - tilde_m) ≤ (1 / 2 : ℝ) * h ^ (11 / 8 : ℝ) := by
    have hfx : ∀ p, vecFwdDiffX N h (um - tilde_m) p =
        if p.1.1 + 1 < N then ![0, 0, ε₀] else 0 := fun p ↦ by
      rw [het_eq]; ext a; rw [vecFwdDiffX_apply]; split_ifs with hi
      · have htd : t (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2) - t p = h := by dsimp [t]; push_cast; ring
        fin_cases a <;> dsimp <;>
          [simp; simp; rw [← mul_sub, htd, mul_div_cancel_right₀ _ hh_pos.ne']]
      · rfl
    have hfy : vecFwdDiffY N h (um - tilde_m) = 0 := by
      rw [het_eq]; ext p a; rw [vecFwdDiffY_apply]; split_ifs <;> simp [t]
    have hfz : vecFwdDiffZ N h (um - tilde_m) = 0 := by
      rw [het_eq]; ext p a; rw [vecFwdDiffZ_apply]; split_ifs <;> simp [t]
    have hgsq : gridGradNormSq N h (um - tilde_m) ≤ ε₀ ^ 2 := by
      rw [gridGradNormSq_eq_sum_diff, hfy, hfz, gridNormSq_zero, add_zero, add_zero]
      refine gridNormSq_le_pt hN fun p ↦ ?_; rw [hfx]
      split_ifs <;> [rw [vecSqNorm_triple]; rw [vecSqNorm_zero]] <;> linarith [sq_nonneg ε₀]
    have hrpow :=
      Real.rpow_le_rpow_of_exponent_ge hh_pos hk_le1 (by norm_num : (11 / 8 : ℝ) ≤ 15 / 8)
    rw [gridGradL2Norm_apply, Real.sqrt_le_iff]
    exact ⟨by positivity, hgsq.trans (pow_le_pow_left₀ hε₀_pos.le (by dsimp [ε₀]; linarith) 2)⟩
  let p₀ : Fin N × Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩, ⟨0, hN⟩)
  let p₁ : Fin N × Fin N × Fin N := (⟨1, hN2⟩, ⟨0, hN⟩, ⟨0, hN⟩)
  have hp0_lt : p₀.1.1 + 1 < N := by dsimp [p₀]; omega
  have hp0_step : (⟨p₀.1.1 + 1, hp0_lt⟩, p₀.2.1, p₀.2.2) = p₁ := rfl
  have ht0 : t p₀ = 0 := by dsimp [t, p₀]; simp
  have ht1 : t p₁ = h := by dsimp [t, p₁]; simp
  have hr_pos : ∀ p, 0 < vecNorm (tilde_m p) := fun p ↦ by
    rw [vecNorm_apply, Real.sqrt_pos]
    have hum1 : vecSqNorm (um p) = 1 := by rw [← vecNorm_sq, hum p, one_pow]
    rw [vecSqNorm_eq_sum] at hum1 ⊢; dsimp [tilde_m, um] at hum1 ⊢; simp at hum1 ⊢
    nlinarith [sq_nonneg (ε₀ * t p)]
  have he2 : ∀ p, (um - projUnitSphere tilde_m) p 2 = ε₀ * t p / vecNorm (tilde_m p) := fun p ↦ by
    simp only [Pi.sub_apply, projUnitSphere_apply, Pi.smul_apply, smul_eq_mul]
    rw [show um p 2 = 0 from rfl, show tilde_m p 2 = -(ε₀ * t p) by dsimp [tilde_m, um]; simp]
    ring
  refine ⟨N, h, um, tilde_m, hN2, hh_pos, hk_le_k₀, by simp only [one_mul]; exact le_rfl,
    hum, hum_grad, hl2, hgrad, ?_, ?_, ?_, ?_, ?_⟩
  · refine gridGradNormSq_pos_of_fwdX hh_pos p₀ 1 ?_
    rw [vecFwdDiffX_apply, dite_eq_left hp0_lt, hp0_step]; dsimp [um]; rw [ht0, ht1]
    rw [show (2 * h / (1 + h ^ 2) - 2 * 0 / (1 + 0 ^ 2)) / h = 2 / (1 + h ^ 2) by
      field_simp [hh_pos.ne']; ring]; positivity
  · refine gridNormSq_pos_of_component hh_pos p₁ 2 ?_; rw [het_eq]; dsimp; rw [ht1]; positivity
  · refine gridGradNormSq_pos_of_fwdX hh_pos p₀ 2 ?_
    rw [het_eq, vecFwdDiffX_apply, dite_eq_left hp0_lt, hp0_step]; dsimp
    rw [ht0, ht1, mul_zero, sub_zero, mul_div_cancel_right₀ _ hh_pos.ne']; exact hε₀_pos.ne'
  · refine gridNormSq_pos_of_component hh_pos p₁ 2 ?_
    rw [he2, ht1]; exact ne_of_gt (div_pos (mul_pos hε₀_pos hh_pos) (hr_pos p₁))
  · refine gridGradNormSq_pos_of_fwdX hh_pos p₀ 2 ?_
    rw [vecFwdDiffX_apply, dite_eq_left hp0_lt, hp0_step, he2 p₁, he2 p₀, ht1, ht0,
      show (ε₀ * h / vecNorm (tilde_m p₁) - ε₀ * 0 / vecNorm (tilde_m p₀)) / h =
        ε₀ / vecNorm (tilde_m p₁) by field_simp [hh_pos.ne']; ring]
    exact ne_of_gt (div_pos hε₀_pos (hr_pos p₁))

end NonVacuity

end Papers.arxiv_2111_07537
