module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Hang Xiao,
   "Explicit continuation methods with L-BFGS updating formulas for linearly constrained
   optimization problems", arXiv:2101.07055, https://arxiv.org/abs/2101.07055. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07055.QuasiNewton

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Upper Bounds, Rayleigh Lower Bound, and Matrix-Free L-BFGS Step Equivalence

This module establishes the upper eigenvalue and operator-norm bounds for `lbfgsMatrix`, the
active-branch Rayleigh-quotient lower bound on `maxEigenvalue`, the equivalence between the
matrix-free search direction `lbfgsDirection` and `-(lbfgsMatrix θ s y).toEuclideanLin pg`,
subspace invariance under linear projections, descent and norm bounds for `lbfgsDirection`, and a
concrete `Fin 2` active-branch witness.

## Main declarations

- **Spectral and operator-norm upper bounds**: `eigenvalues_lbfgsMatrix_lt_of_gt`,
  `eigenvalues_lbfgsMatrix_le_of_norm_le`, `norm_lbfgsMatrix_le`,
  `norm_toEuclideanLin_lbfgsMatrix_le`, `maxEigenvalue_lbfgsMatrix_lt_of_gt`,
  `maxEigenvalue_lbfgsMatrix_le_of_norm_le`.
- **Rayleigh identity and lower bound**: `inner_self_lbfgsMatrix_of_gt`,
  `maxEigenvalue_lbfgsMatrix_ge_of_gt`.
- **Matrix-free step equivalence and subspace invariance**: `lbfgsDirection_eq_neg_toEuclideanLin`,
  `proj_lbfgsDirection_eq`, `neg_toEuclideanLin_mul_lbfgsMatrix_eq`.
- **Direction bounds and `Fin 2` witness**: `inner_lbfgsDirection_le_neg_half_norm_sq`,
  `norm_lbfgsDirection_le`, `lbfgsMatrix_fin_two_active_witness`.

## Source correspondence

From `arXiv:2101.07055v1` (`ptctrlbfgs.tex`), Section 2.3 and Lemma 3.2:

- Matrix-free search direction `\eqref{SEXPTC}` (lines 586--603):
  `lbfgsDirection_eq_neg_toEuclideanLin`, `proj_lbfgsDirection_eq`,
  `neg_toEuclideanLin_mul_lbfgsMatrix_eq`.
- Spectral and operator-norm upper bounds `\eqref{TWOEIGS}`--`\eqref{UBHPGK}` in Lemma 3.2
  (lines 880--921): `eigenvalues_lbfgsMatrix_lt_of_gt`, `eigenvalues_lbfgsMatrix_le_of_norm_le`,
  `norm_lbfgsMatrix_le`, `norm_toEuclideanLin_lbfgsMatrix_le`, `inner_self_lbfgsMatrix_of_gt`,
  `maxEigenvalue_lbfgsMatrix_ge_of_gt`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2101_07055

/-! ### Spectral Upper Bounds, Operator-Norm Bounds, and Rayleigh Lower Bound -/

section SpectralUpperAndRayleighBounds

private lemma norm_sq_sub_smul_unit {m : Type*} [Fintype m]
    {u w : EuclideanSpace ℝ m} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖w - ⟪u, w⟫_ℝ • u‖ ^ 2 = 1 - ⟪u, w⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (w - _), inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq w, real_inner_self_eq_norm_sq u, real_inner_comm w u, hw, hu]
  ring

private lemma inner_sub_smul_unit {m : Type*} [Fintype m]
    {u v z : EuclideanSpace ℝ m} (hu : ‖u‖ = 1) :
    ⟪v - ⟪u, v⟫_ℝ • u, z - ⟪u, z⟫_ℝ • u⟫_ℝ = ⟪v, z⟫_ℝ - ⟪u, v⟫_ℝ * ⟪u, z⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq u,
    hu, one_pow, real_inner_comm u v]
  ring

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma eigenvectorBasis_ne_zero {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    hA.eigenvectorBasis i ≠ 0 := by
  intro h0
  have hnorm : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  rw [h0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma toEuclideanLin_lbfgsMatrix_self_left {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) :
    (lbfgsMatrix θ s y).toEuclideanLin s =
      -((‖s‖ ^ 2 / ⟪y, s⟫_ℝ) • y) + (2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪y, s⟫_ℝ ^ 2) • s := by
  have hys : ⟪y, s⟫_ℝ ≠ 0 := inner_symm_ne_zero_of_safeguard hθ hcurv
  rw [toEuclideanLin_lbfgsMatrix_of_gt hcurv, div_self hys, one_smul, real_inner_self_eq_norm_sq]
  abel

private lemma cos_sq_lt_two_mul_inner_lbfgsInvMatrix_unit {θ : ℝ} {s y z : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) (hz : ‖z‖ = 1) :
    ⟪s, y⟫_ℝ ^ 2 / (‖s‖ ^ 2 * ‖y‖ ^ 2) <
      2 * ⟪z, (lbfgsInvMatrix θ s y).toEuclideanLin z⟫_ℝ := by
  have hs_pos : 0 < ‖s‖ := norm_left_pos_of_safeguard hθ hcurv
  have hy_pos : 0 < ‖y‖ := norm_right_pos_of_safeguard hθ hcurv
  have hsy_ne : ⟪s, y⟫_ℝ ≠ 0 := inner_ne_zero_of_safeguard hθ hcurv
  set u : EuclideanSpace ℝ n := ‖s‖⁻¹ • s
  set v : EuclideanSpace ℝ n := ‖y‖⁻¹ • y
  set c : ℝ := ⟪u, v⟫_ℝ
  set α : ℝ := ⟪u, z⟫_ℝ
  set β : ℝ := ⟪v, z⟫_ℝ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have hc_sq : c ^ 2 = ⟪s, y⟫_ℝ ^ 2 / (‖s‖ ^ 2 * ‖y‖ ^ 2) := by
    simp only [c, u, v, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [hs_pos.ne', hy_pos.ne']
  have hc_pos : 0 < c ^ 2 := hc_sq ▸
    div_pos (sq_pos_of_ne_zero hsy_ne) (mul_pos (sq_pos_of_pos hs_pos) (sq_pos_of_pos hy_pos))
  have hα_sq : α ^ 2 = ⟪s, z⟫_ℝ ^ 2 / ‖s‖ ^ 2 := by
    simp only [α, u, inner_smul_left, RCLike.conj_to_real]; field_simp [hs_pos.ne']
  have hβ_sq : β ^ 2 = ⟪y, z⟫_ℝ ^ 2 / ‖y‖ ^ 2 := by
    simp only [β, v, inner_smul_left, RCLike.conj_to_real]; field_simp [hy_pos.ne']
  have hQ : ⟪z, (lbfgsInvMatrix θ s y).toEuclideanLin z⟫_ℝ = (1 - α ^ 2) + β ^ 2 := by
    rw [inner_lbfgsInvMatrix_of_gt hcurv, hz, one_pow, hα_sq, hβ_sq]
  have hv_perp : ‖v - c • u‖ ^ 2 = 1 - c ^ 2 := norm_sq_sub_smul_unit hu_norm hv_norm
  have hz_perp : ‖z - α • u‖ ^ 2 = 1 - α ^ 2 := norm_sq_sub_smul_unit hu_norm hz
  have hinner_perp : ⟪v - c • u, z - α • u⟫_ℝ = β - c * α := inner_sub_smul_unit hu_norm
  have hcs : (β - c * α) ^ 2 ≤ (1 - c ^ 2) * (1 - α ^ 2) := by
    have hsq := mul_self_le_mul_self (abs_nonneg _) (abs_real_inner_le_norm (v - c • u) (z - α • u))
    simpa only [← sq, sq_abs, hinner_perp, mul_pow, hv_perp, hz_perp] using hsq
  have hα_le : 0 ≤ 1 - α ^ 2 := hz_perp ▸ sq_nonneg ‖z - α • u‖
  rw [← hc_sq, hQ]
  set D := (1 - c ^ 2) * (1 - α ^ 2) - (β - c * α) ^ 2
  have hD : 0 ≤ D := sub_nonneg.mpr hcs
  have hid : 2 * ((1 - α ^ 2) + β ^ 2) - c ^ 2 =
      2 * D + (2 * β - c * α) ^ 2 + c ^ 2 * (1 - α ^ 2) := by simp only [D]; ring
  by_contra! hle
  have hprod0 : c ^ 2 * (1 - α ^ 2) ≤ 0 := by nlinarith [sq_nonneg (2 * β - c * α)]
  have hα1 : 1 - α ^ 2 = 0 := by nlinarith
  have hβc : β - c * α = 0 := by
    have h0 : (1 - c ^ 2) * (1 - α ^ 2) = 0 := by rw [hα1, mul_zero]
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have h2β : (2 * β - c * α) ^ 2 = c ^ 2 := by
    rw [sub_eq_zero.mp hβc]
    have hα_sq1 : α ^ 2 = 1 := by linarith
    calc (2 * (c * α) - c * α) ^ 2 = c ^ 2 * α ^ 2 := by ring
      _ = c ^ 2 := by rw [hα_sq1, mul_one]
  have hcα0 : c ^ 2 * (1 - α ^ 2) = 0 := by rw [hα1, mul_zero]
  linarith

/-- In the active branch `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|` with `0 ≤ θ`, every eigenvalue of
`lbfgsMatrix θ s y` is strictly bounded above by `2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2`. -/
theorem eigenvalues_lbfgsMatrix_lt_of_gt {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) (i : n) :
    (isHermitian_lbfgsMatrix θ s y).eigenvalues i <
      2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2 := by
  set hH := isHermitian_lbfgsMatrix θ s y
  set μ := hH.eigenvalues i
  have hμ : 0 < μ := (posDef_lbfgsMatrix_of_nonneg hθ s y).eigenvalues_pos i
  have hsy2 : 0 < ⟪s, y⟫_ℝ ^ 2 := sq_pos_of_ne_zero (inner_ne_zero_of_safeguard hθ hcurv)
  have hs2 : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_left_pos_of_safeguard hθ hcurv)
  have hy2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_right_pos_of_safeguard hθ hcurv)
  have hlt := cos_sq_lt_two_mul_inner_lbfgsInvMatrix_unit hθ hcurv
    (hH.eigenvectorBasis.norm_eq_one i)
  rw [inner_eigenvectorBasis_lbfgsInvMatrix hθ s y i, div_lt_iff₀ (mul_pos hs2 hy2)] at hlt
  rw [lt_div_iff₀ hsy2]
  have h2 : μ * (2 * μ⁻¹) = 2 := by field_simp [hμ.ne']
  calc μ * ⟪s, y⟫_ℝ ^ 2
      < μ * (2 * μ⁻¹ * (‖s‖ ^ 2 * ‖y‖ ^ 2)) := mul_lt_mul_of_pos_left hlt hμ
    _ = (μ * (2 * μ⁻¹)) * (‖s‖ ^ 2 * ‖y‖ ^ 2) := by ring
    _ = 2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 := by rw [h2]; ring

/-- Under `0 < θ` and the Lipschitz-type bound `‖y‖ ≤ L * ‖s‖`, every eigenvalue of
`lbfgsMatrix θ s y` is at most `max 1 (2 * L ^ 2 / θ ^ 2)`. -/
theorem eigenvalues_lbfgsMatrix_le_of_norm_le {θ L : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 < θ) (hy : ‖y‖ ≤ L * ‖s‖) (i : n) :
    (isHermitian_lbfgsMatrix θ s y).eigenvalues i ≤ max 1 (2 * L ^ 2 / θ ^ 2) := by
  by_cases hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|
  · refine (eigenvalues_lbfgsMatrix_lt_of_gt hθ.le hcurv i).le.trans
      (le_trans ?_ (le_max_right 1 (2 * L ^ 2 / θ ^ 2)))
    have hsy2 : 0 < ⟪s, y⟫_ℝ ^ 2 := sq_pos_of_ne_zero (inner_ne_zero_of_safeguard hθ.le hcurv)
    have hθs_le : (θ * ‖s‖ ^ 2) ^ 2 ≤ ⟪s, y⟫_ℝ ^ 2 := by
      simpa only [← sq, sq_abs] using
        mul_self_le_mul_self (mul_nonneg hθ.le (sq_nonneg ‖s‖)) hcurv.le
    have hy_sq : ‖y‖ ^ 2 ≤ L ^ 2 * ‖s‖ ^ 2 := by
      simpa only [← sq, mul_pow] using mul_self_le_mul_self (norm_nonneg y) hy
    rw [div_le_div_iff₀ hsy2 (sq_pos_of_pos hθ)]
    calc 2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 * θ ^ 2
        ≤ 2 * (L ^ 2 * ‖s‖ ^ 2) * ‖s‖ ^ 2 * θ ^ 2 := by gcongr
      _ = 2 * L ^ 2 * (θ * ‖s‖ ^ 2) ^ 2 := by ring
      _ ≤ 2 * L ^ 2 * ⟪s, y⟫_ℝ ^ 2 := by gcongr
  · set hH := isHermitian_lbfgsMatrix θ s y
    have hv := hH.toEuclideanLin_eigenvectorBasis i
    rw [toEuclideanLin_lbfgsMatrix_of_le (not_lt.mp hcurv) (hH.eigenvectorBasis i)] at hv
    have heig1 : hH.eigenvalues i = 1 :=
      (smul_left_injective ℝ (eigenvectorBasis_ne_zero hH i)
        (by simpa only [one_smul, RCLike.ofReal_real_eq_id, id_eq] using hv)).symm
    rw [heig1]
    exact le_max_left 1 (2 * L ^ 2 / θ ^ 2)

/-- Euclidean `L²` operator-norm upper bound
`‖lbfgsMatrix θ s y‖ ≤ max 1 (2 * L ^ 2 / θ ^ 2)` under `0 < θ` and `‖y‖ ≤ L * ‖s‖`. -/
theorem norm_lbfgsMatrix_le {θ L : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 < θ) (hy : ‖y‖ ≤ L * ‖s‖) :
    ‖lbfgsMatrix θ s y‖ ≤ max 1 (2 * L ^ 2 / θ ^ 2) := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues (isHermitian_lbfgsMatrix θ s y)]
  refine (pi_norm_le_iff_of_nonneg
    (zero_le_one.trans (le_max_left 1 (2 * L ^ 2 / θ ^ 2)))).2 fun i ↦ ?_
  rw [Real.norm_of_nonneg ((posDef_lbfgsMatrix hθ s y).eigenvalues_pos i).le]
  exact eigenvalues_lbfgsMatrix_le_of_norm_le hθ hy i

/-- Operator-action bound
`‖(lbfgsMatrix θ s y).toEuclideanLin z‖ ≤ max 1 (2 * L ^ 2 / θ ^ 2) * ‖z‖`
under `0 < θ` and `‖y‖ ≤ L * ‖s‖`. -/
theorem norm_toEuclideanLin_lbfgsMatrix_le {θ L : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 < θ) (hy : ‖y‖ ≤ L * ‖s‖) (z : EuclideanSpace ℝ n) :
    ‖(lbfgsMatrix θ s y).toEuclideanLin z‖ ≤ max 1 (2 * L ^ 2 / θ ^ 2) * ‖z‖ := by
  calc ‖(lbfgsMatrix θ s y).toEuclideanLin z‖
      = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (lbfgsMatrix θ s y) z‖ := rfl
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (lbfgsMatrix θ s y)‖ * ‖z‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (lbfgsMatrix θ s y)).le_opNorm z
    _ = ‖lbfgsMatrix θ s y‖ * ‖z‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
    _ ≤ max 1 (2 * L ^ 2 / θ ^ 2) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (norm_lbfgsMatrix_le hθ hy) (norm_nonneg z)

/-- Active-branch quadratic-form identity along `s`:
`⟪s, (lbfgsMatrix θ s y).toEuclideanLin s⟫_ℝ = (2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2 - 1) * ‖s‖ ^ 2`
for `0 ≤ θ` and `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`. -/
theorem inner_self_lbfgsMatrix_of_gt {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) :
    ⟪s, (lbfgsMatrix θ s y).toEuclideanLin s⟫_ℝ =
      (2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2 - 1) * ‖s‖ ^ 2 := by
  have hsy : ⟪s, y⟫_ℝ ≠ 0 := inner_ne_zero_of_safeguard hθ hcurv
  rw [toEuclideanLin_lbfgsMatrix_self_left hθ hcurv, inner_add_right, inner_neg_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm s y]
  field_simp [hsy]; ring

/-- On a nonempty finite index type, `maxEigenvalue` of `lbfgsMatrix θ s y` is strictly bounded
above by `2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2` in the active branch. -/
theorem maxEigenvalue_lbfgsMatrix_lt_of_gt [Nonempty n] {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) :
    (isHermitian_lbfgsMatrix θ s y).maxEigenvalue <
      2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2 := by
  obtain ⟨i, hi⟩ := (isHermitian_lbfgsMatrix θ s y).isGreatest_range_eigenvalues_maxEigenvalue.1
  exact hi ▸ eigenvalues_lbfgsMatrix_lt_of_gt hθ hcurv i

/-- On a nonempty finite index type, `maxEigenvalue` of `lbfgsMatrix θ s y` is bounded above by
`max 1 (2 * L ^ 2 / θ ^ 2)` when `0 < θ` and `‖y‖ ≤ L * ‖s‖`. -/
theorem maxEigenvalue_lbfgsMatrix_le_of_norm_le [Nonempty n] {θ L : ℝ}
    {s y : EuclideanSpace ℝ n} (hθ : 0 < θ) (hy : ‖y‖ ≤ L * ‖s‖) :
    (isHermitian_lbfgsMatrix θ s y).maxEigenvalue ≤ max 1 (2 * L ^ 2 / θ ^ 2) := by
  obtain ⟨i, hi⟩ := (isHermitian_lbfgsMatrix θ s y).isGreatest_range_eigenvalues_maxEigenvalue.1
  exact hi ▸ eigenvalues_lbfgsMatrix_le_of_norm_le hθ hy i

/-- Rayleigh-quotient lower bound on `maxEigenvalue` in the active branch:
`2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2 - 1 ≤ (isHermitian_lbfgsMatrix θ s y).maxEigenvalue` for
`0 ≤ θ` and `θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|`. -/
theorem maxEigenvalue_lbfgsMatrix_ge_of_gt [Nonempty n] {θ : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 ≤ θ) (hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|) :
    2 * ‖y‖ ^ 2 * ‖s‖ ^ 2 / ⟪s, y⟫_ℝ ^ 2 - 1 ≤
      (isHermitian_lbfgsMatrix θ s y).maxEigenvalue := by
  have hs2 : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_left_pos_of_safeguard hθ hcurv)
  have hle : ⟪s, (lbfgsMatrix θ s y).toEuclideanLin s⟫_ℝ ≤
      (isHermitian_lbfgsMatrix θ s y).maxEigenvalue * ‖s‖ ^ 2 := by
    simpa only [RCLike.re_to_real] using
      (isHermitian_lbfgsMatrix θ s y).re_inner_le_maxEigenvalue_mul_norm_sq s
  rw [inner_self_lbfgsMatrix_of_gt hθ hcurv] at hle
  exact le_of_mul_le_mul_right hle hs2

end SpectralUpperAndRayleighBounds

/-! ### Matrix-Free Step Equivalence, Subspace Invariance, and `Fin 2` Benchmark Witness -/

section StepEquivalence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_mul_apply (A B : Matrix n n ℝ) (z : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin z = A.toEuclideanLin (B.toEuclideanLin z) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Matrix-free step identity: `lbfgsDirection θ s y pg = -(lbfgsMatrix θ s y).toEuclideanLin pg`
for all `θ`, `s`, `y`, and `pg`. -/
theorem lbfgsDirection_eq_neg_toEuclideanLin (θ : ℝ) (s y pg : EuclideanSpace ℝ n) :
    lbfgsDirection θ s y pg = -(lbfgsMatrix θ s y).toEuclideanLin pg := by
  by_cases hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|
  · rw [lbfgsDirection_of_gt hcurv, toEuclideanLin_lbfgsMatrix_of_gt hcurv]; abel
  · rw [lbfgsDirection_of_le (not_lt.mp hcurv),
      toEuclideanLin_lbfgsMatrix_of_le (not_lt.mp hcurv)]

/-- Subspace invariance of `lbfgsDirection`: if `P.toEuclideanLin` fixes `s`, `y`, and `pg`, then
it also fixes `lbfgsDirection θ s y pg`. -/
theorem proj_lbfgsDirection_eq (θ : ℝ) {P : Matrix n n ℝ} {s y pg : EuclideanSpace ℝ n}
    (hs : P.toEuclideanLin s = s) (hy : P.toEuclideanLin y = y)
    (hpg : P.toEuclideanLin pg = pg) :
    P.toEuclideanLin (lbfgsDirection θ s y pg) = lbfgsDirection θ s y pg := by
  by_cases hcurv : θ * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ|
  · rw [lbfgsDirection_of_gt hcurv]; simp only [map_sub, map_add, map_neg, map_smul, hs, hy, hpg]
  · rw [lbfgsDirection_of_le (not_lt.mp hcurv), map_neg, hpg]

/-- Projected quasi-Newton direction identity: if `P.toEuclideanLin` fixes `s`, `y`, and `pg`,
then `-(P * lbfgsMatrix θ s y).toEuclideanLin pg = lbfgsDirection θ s y pg`. -/
theorem neg_toEuclideanLin_mul_lbfgsMatrix_eq (θ : ℝ) {P : Matrix n n ℝ}
    {s y pg : EuclideanSpace ℝ n} (hs : P.toEuclideanLin s = s)
    (hy : P.toEuclideanLin y = y) (hpg : P.toEuclideanLin pg = pg) :
    -(P * lbfgsMatrix θ s y).toEuclideanLin pg = lbfgsDirection θ s y pg := by
  have hneg : (lbfgsMatrix θ s y).toEuclideanLin pg = -lbfgsDirection θ s y pg := by
    rw [lbfgsDirection_eq_neg_toEuclideanLin, neg_neg]
  rw [toEuclideanLin_mul_apply, hneg, map_neg, proj_lbfgsDirection_eq θ hs hy hpg, neg_neg]

end StepEquivalence

section DirectionBoundsAndWitness

variable {n : Type*} [Fintype n]

/-- Descent bound for `lbfgsDirection`: for `0 ≤ θ`,
`⟪pg, lbfgsDirection θ s y pg⟫_ℝ ≤ -(1 / 2) * ‖pg‖ ^ 2`. -/
theorem inner_lbfgsDirection_le_neg_half_norm_sq {θ : ℝ} (hθ : 0 ≤ θ)
    (s y pg : EuclideanSpace ℝ n) :
    ⟪pg, lbfgsDirection θ s y pg⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖pg‖ ^ 2 := by
  classical
  rw [lbfgsDirection_eq_neg_toEuclideanLin, inner_neg_right]
  linarith [half_mul_norm_sq_le_inner_lbfgsMatrix_of_nonneg hθ s y pg]

/-- Norm bound for `lbfgsDirection`: when `0 < θ` and `‖y‖ ≤ L * ‖s‖`,
`‖lbfgsDirection θ s y pg‖ ≤ max 1 (2 * L ^ 2 / θ ^ 2) * ‖pg‖`. -/
theorem norm_lbfgsDirection_le {θ L : ℝ} {s y : EuclideanSpace ℝ n}
    (hθ : 0 < θ) (hy : ‖y‖ ≤ L * ‖s‖) (pg : EuclideanSpace ℝ n) :
    ‖lbfgsDirection θ s y pg‖ ≤ max 1 (2 * L ^ 2 / θ ^ 2) * ‖pg‖ := by
  classical
  rw [lbfgsDirection_eq_neg_toEuclideanLin, norm_neg]
  exact norm_toEuclideanLin_lbfgsMatrix_le hθ hy pg

/-- Concrete active-branch `Fin 2` benchmark witness (`θ = 1 / 4`, `s = (1, 0)`, `y = (1, 1)`)
verifying strict safeguard activation, `lbfgsMatrix ≠ 1`, positive definiteness, and non-degenerate
two-sided eigenvalue bounds `1 / 2 < minEigenvalue < 1` and `3 ≤ maxEigenvalue < 4`. -/
theorem lbfgsMatrix_fin_two_active_witness :
    let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    let H : Matrix (Fin 2) (Fin 2) ℝ := lbfgsMatrix (1 / 4) s y
    (1 / 4 : ℝ) * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ| ∧
      H = Matrix.of ![![(3 : ℝ), -1], ![-1, 1]] ∧
      H ≠ 1 ∧
      H.PosDef ∧
      (1 / 2 : ℝ) < (isHermitian_lbfgsMatrix (1 / 4) s y).minEigenvalue ∧
      (isHermitian_lbfgsMatrix (1 / 4) s y).minEigenvalue < 1 ∧
      3 ≤ (isHermitian_lbfgsMatrix (1 / 4) s y).maxEigenvalue ∧
      (isHermitian_lbfgsMatrix (1 / 4) s y).maxEigenvalue < 4 := by
  dsimp only
  set s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
  have hs2 : ‖s‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [s, Fin.sum_univ_two]
  have hy2 : ‖y‖ ^ 2 = 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [y, Fin.sum_univ_two]; norm_num
  have hw2 : ‖w‖ ^ 2 = 5 := by rw [EuclideanSpace.norm_sq_eq]; simp [w, Fin.sum_univ_two]; norm_num
  have hsy : ⟪s, y⟫_ℝ = 1 := by simp [s, y, PiLp.inner_apply, Fin.sum_univ_two]
  have hys : ⟪y, s⟫_ℝ = 1 := by rw [real_inner_comm, hsy]
  have hsw : ⟪s, w⟫_ℝ = 1 := by simp [s, w, PiLp.inner_apply, Fin.sum_univ_two]
  have hyw : ⟪y, w⟫_ℝ = 3 := by simp [y, w, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hcurv : (1 / 4 : ℝ) * ‖s‖ ^ 2 < |⟪s, y⟫_ℝ| := by rw [hs2, hsy]; norm_num
  have hmat : lbfgsMatrix (1 / 4) s y = Matrix.of ![![(3 : ℝ), -1], ![-1, 1]] := by
    rw [lbfgsMatrix_of_gt hcurv, hy2, hys]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [s, y]
  have hne : lbfgsMatrix (1 / 4) s y ≠ 1 := by
    intro h1
    have h00 := congrFun (congrFun h1 0) 0
    rw [hmat] at h00; norm_num at h00
  have hmin_lt_one : (isHermitian_lbfgsMatrix (1 / 4) s y).minEigenvalue < 1 := by
    have hle : (isHermitian_lbfgsMatrix (1 / 4) s y).minEigenvalue * ‖w‖ ^ 2 ≤
        ⟪w, (lbfgsMatrix (1 / 4) s y).toEuclideanLin w⟫_ℝ := by
      simpa only [RCLike.re_to_real] using
        (isHermitian_lbfgsMatrix (1 / 4) s y).minEigenvalue_mul_norm_sq_le_re_inner w
    rw [toEuclideanLin_lbfgsMatrix_of_gt hcurv w, hsw, hyw, hy2, hys, hw2] at hle
    have hinner_w : ⟪w, w - (1 / 1 : ℝ) • y - (3 / 1 : ℝ) • s +
        (2 * 2 * 1 / 1 ^ 2 : ℝ) • s⟫_ℝ = 3 := by
      simp only [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hw2, real_inner_comm y w, real_inner_comm s w, hyw, hsw]
      norm_num
    linarith
  have hmax_ge : 3 ≤ (isHermitian_lbfgsMatrix (1 / 4) s y).maxEigenvalue := by
    have hge := maxEigenvalue_lbfgsMatrix_ge_of_gt (by norm_num) hcurv
    rw [hy2, hs2, hsy] at hge; linarith
  have hmax_lt : (isHermitian_lbfgsMatrix (1 / 4) s y).maxEigenvalue < 4 := by
    have hlt := maxEigenvalue_lbfgsMatrix_lt_of_gt (by norm_num) hcurv
    rw [hy2, hs2, hsy] at hlt; linarith
  exact ⟨hcurv, hmat, hne, posDef_lbfgsMatrix (by norm_num) s y,
    half_lt_minEigenvalue_lbfgsMatrix (by norm_num) s y, hmin_lt_one, hmax_ge, hmax_lt⟩

end DirectionBoundsAndWitness

end Papers.arxiv_2101_07055
