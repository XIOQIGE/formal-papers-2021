module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinming Wen, Xiao Wen Chang, "On the
   Success Probability of Three Detectors for the Box-Constrained Integer Linear Model",
   arXiv:2108.00492 (v1), https://arxiv.org/abs/2108.00492. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2108_00492.BILSSuccessProb
public import Papers.arxiv_2108_00492.RoundingBabai

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Theorem 8 BILS Upper Bound, Appendix E Dual Box Analysis, and Diagonal Tightness

This module formalizes Theorem 8 (`\label{t:PBLRUB}`, `\eqref{e:PBLRUB}`), its proof in Appendix E
(`\label{ss:pfPBLRUB}`, `\eqref{e:pdbu_ine}`–`\eqref{eq:bS}`), and the Section III-B
(`\label{s:PBBBL}`) diagonal-matrix tightness analysis of Jinming Wen and Xiao-Wen Chang, *"On the
Success Probability of Three Detectors for the Box-Constrained Integer Linear Model"*
(`arXiv:2108.00492v1`).

## Main declarations

* `Papers.arxiv_2108_00492.bilsDualVoronoiRegion`,
  `Papers.arxiv_2108_00492.bilsDualBoxRadius`,
  `Papers.arxiv_2108_00492.bilsDualVoronoiRegion_subset_closure_scaledBoxRoundingInterval`,
  `Papers.arxiv_2108_00492.bilsDualVoronoiRegion_subset_scaledBoxRoundingInterval`:
  the transformed dual Voronoi region `\bar{\mathcal{S}}(\hat{x})` (`\eqref{eq:bS}`), the dual box
  coordinate radii `\|R e_i\|_2^2 / 2` (`\eqref{e:Ihbxi}`), and the inclusion into the dual box
  `\hat{\mathcal{I}}(\hat{x})` (`\eqref{e:Ihbx}`).
* `Papers.arxiv_2108_00492.detBILSSuccessProb_eq_dualVoronoi_integral`,
  `Papers.arxiv_2108_00492.detBILSSuccessProb_le_dualBox_integral`:
  the dual-variable Gaussian integral representation (`\eqref{eq:pdbl}`) and dual-box upper bound
  (`\eqref{e:pdbu_ine}`) on `P_{\mathrm{D}}^{\mathrm{BL}}(\hat{x})`.
* `Papers.arxiv_2108_00492.bilsUpperBoundMu`,
  `Papers.arxiv_2108_00492.randBILSSuccessProb_le_bilsUpperBoundMu`:
  the closed-form upper bound `\mu^{\mathrm{BL}}` (`\eqref{e:PBLRUB}`) and Theorem 8
  (`\label{t:PBLRUB}`): `P_{\mathrm{R}}^{\mathrm{BL}} \le \mu^{\mathrm{BL}}`.
* `Papers.arxiv_2108_00492.bilsUpperBoundMu_eq_randBoxBabaiSuccessProb_of_isDiag`,
  `Papers.arxiv_2108_00492.randBILSSuccessProb_eq_randBoxBabaiSuccessProb_of_isDiag`,
  `Papers.arxiv_2108_00492.randBILSSuccessProb_eq_bilsUpperBoundMu_of_isDiag`,
  `Papers.arxiv_2108_00492.boxBabaiDetector_eq_boxRoundingDetector_of_isDiag`,
  `Papers.arxiv_2108_00492.isBILSSolution_boxBabaiDetector_of_isDiag`:
  Section III-B diagonal-matrix tightness (`\mu^{\mathrm{BL}} = P_{\mathrm{R}}^{\mathrm{BB}} =
  P_{\mathrm{R}}^{\mathrm{BL}}` and optimality of `x^{\mathrm{BB}}` when `R` is diagonal).

## Source correspondence

* Section II-D, Theorem 8 (`\label{t:PBLRUB}`, `\eqref{e:PBLRUB}`).
* Section III-B (`\label{s:PBBBL}`, lines 926–933).
* Appendix E (`\label{ss:pfPBLRUB}`, `\eqref{e:pdbu_ine}`–`\eqref{eq:bS}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2108_00492

/-! ### 1. Inverse-transpose properties for upper triangular matrices -/

/-- For an upper triangular matrix `R` with positive diagonal entries, `R⁻¹` is upper triangular. -/
theorem blockTriangular_inv_of_pos_diag {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) :
    R⁻¹.BlockTriangular id := by
  have hunit : IsUnit R.det := isUnit_det_of_blockTriangular hR hR_pos
  rcases (R.isUnit_iff_isUnit_det.mpr hunit).nonempty_invertible with ⟨_⟩
  exact Matrix.blockTriangular_inv_of_blockTriangular hR

/-- For an upper triangular matrix `R` with positive diagonal entries, `((Rᵀ)⁻¹)ᵀ` is upper
triangular (`(Rᵀ)⁻¹` is lower triangular). -/
theorem blockTriangular_transpose_inv_transpose {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) :
    ((Rᵀ)⁻¹)ᵀ.BlockTriangular id := by
  rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  exact blockTriangular_inv_of_pos_diag hR hR_pos

/-- Diagonal entries of the inverse of an upper triangular matrix `R` with positive diagonal
entries are the reciprocals `(R i i)⁻¹`. -/
theorem inv_apply_diag_of_blockTriangular {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (i : Fin n) :
    R⁻¹ i i = (R i i)⁻¹ := by
  have hunit : IsUnit R.det := isUnit_det_of_blockTriangular hR hR_pos
  have hRinv : R⁻¹.BlockTriangular id := blockTriangular_inv_of_pos_diag hR hR_pos
  have hmul : (R * R⁻¹) i i = 1 := by
    rw [Matrix.mul_nonsing_inv R hunit, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at hmul
  · have hne : R i i ≠ 0 := (hR_pos i).ne'
    exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [hR hlt, zero_mul]
    · rw [hRinv hgt, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- Diagonal entries of `(Rᵀ)⁻¹` for upper triangular `R` with positive diagonal entries are
`(R i i)⁻¹`. -/
theorem transpose_inv_apply_diag {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (i : Fin n) :
    (Rᵀ)⁻¹ i i = (R i i)⁻¹ := by
  rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply,
    inv_apply_diag_of_blockTriangular hR hR_pos i]

/-- Diagonal entries of `(Rᵀ)⁻¹` are positive when `R` is upper triangular with positive diagonal
entries. -/
theorem transpose_inv_diag_pos {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) (i : Fin n) :
    0 < (Rᵀ)⁻¹ i i := by
  rw [transpose_inv_apply_diag hR hR_pos i]
  exact inv_pos.mpr (hR_pos i)

/-- For upper triangular `R`, `\det((Rᵀ)⁻¹) = \prod_{i=1}^n r_{ii}^{-1}`. -/
theorem det_transpose_inv_eq_prod {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) :
    (Rᵀ)⁻¹.det = ∏ i : Fin n, (R i i)⁻¹ := by
  rw [Matrix.det_nonsing_inv, Matrix.det_transpose, Ring.inverse_eq_inv',
    Matrix.det_of_isUpperTriangular hR, Finset.prod_inv_distrib]

/-- For upper triangular `R` with positive diagonal entries, `0 < \det((Rᵀ)⁻¹)`. -/
theorem det_transpose_inv_pos {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i) :
    0 < (Rᵀ)⁻¹.det := by
  rw [det_transpose_inv_eq_prod hR]
  exact Finset.prod_pos fun i _ => inv_pos.mpr (hR_pos i)

/-! ### 2. Appendix E (`\label{ss:pfPBLRUB}`): Dual Voronoi region and dual box upper bound -/

/-- The dual BILS Voronoi region `\bar{\mathcal{S}}(\hat{x})` from Appendix E (`\eqref{eq:bS}`),
obtained from `\mathcal{S}^{\mathrm{BL}}(\hat{x})` under the substitution `\eta = Rᵀ \xi`. -/
def bilsDualVoronoiRegion {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (xhat : Fin n → ℤ) : Set (Fin n → ℝ) :=
  {η : Fin n → ℝ | ∀ x ∈ bilsBox ℓ u,
    (intVecToReal x - intVecToReal xhat) ⬝ᵥ η ≤
      ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2 / 2}

theorem bilsDualVoronoiRegion_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (xhat : Fin n → ℤ) :
    bilsDualVoronoiRegion ℓ u R xhat =
      {η : Fin n → ℝ | ∀ x ∈ bilsBox ℓ u,
        (intVecToReal x - intVecToReal xhat) ⬝ᵥ η ≤
          ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2 / 2} := rfl

@[simp, grind =] theorem mem_bilsDualVoronoiRegion_iff {n : ℕ} {ℓ u : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} {xhat : Fin n → ℤ} {η : Fin n → ℝ} :
    η ∈ bilsDualVoronoiRegion ℓ u R xhat ↔
      ∀ x ∈ bilsBox ℓ u,
        (intVecToReal x - intVecToReal xhat) ⬝ᵥ η ≤
          ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2 / 2 := Iff.rfl

/-- The dual BILS Voronoi region `bilsDualVoronoiRegion ℓ u R xhat` is measurable. -/
theorem measurableSet_bilsDualVoronoiRegion {n : ℕ} (ℓ u : Fin n → ℤ)
    (R : Matrix (Fin n) (Fin n) ℝ) (xhat : Fin n → ℤ) :
    MeasurableSet (bilsDualVoronoiRegion ℓ u R xhat) := by
  have h : bilsDualVoronoiRegion ℓ u R xhat =
      ⋂ x ∈ bilsBox ℓ u, {η : Fin n → ℝ |
        (intVecToReal x - intVecToReal xhat) ⬝ᵥ η ≤
          ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ ^ 2 / 2} := by
    ext η; simp [bilsDualVoronoiRegion_def]
  rw [h]
  refine (bilsBox_finite ℓ u).measurableSet_biInter fun x _ => measurableSet_le ?_ measurable_const
  change Measurable fun η : Fin n → ℝ =>
    ∑ i : Fin n, (intVecToReal x - intVecToReal xhat) i * η i
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

/-- The `i`-th coordinate half-width `\|R e_i\|_2^2 / 2` of the dual box
`\hat{\mathcal{I}}(\hat{x})` from Appendix E (`\eqref{e:Ihbxi}`). -/
def bilsDualBoxRadius {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ‖WithLp.toLp 2 (fun k => R k i)‖ ^ 2 / 2

theorem bilsDualBoxRadius_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    bilsDualBoxRadius R i = ‖WithLp.toLp 2 (fun k => R k i)‖ ^ 2 / 2 := rfl

/-- Every coordinate dual-box radius `bilsDualBoxRadius R i` is non-negative. -/
theorem bilsDualBoxRadius_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ bilsDualBoxRadius R i := by
  rw [bilsDualBoxRadius_def]; positivity

/-- When `R` has positive diagonal entries, every dual-box radius `bilsDualBoxRadius R i` is
strictly positive. -/
theorem bilsDualBoxRadius_pos {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_pos : ∀ i, 0 < R i i) (i : Fin n) :
    0 < bilsDualBoxRadius R i := by
  rw [bilsDualBoxRadius_def]
  have hcol_pos : 0 < ‖WithLp.toLp 2 (fun k => R k i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hi : 0 < ‖R i i‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      exact sq_pos_of_pos (hR_pos i)
    exact hi.trans_le (Finset.single_le_sum (f := fun k : Fin n => ‖R k i‖ ^ 2)
      (fun k _ => sq_nonneg ‖R k i‖) (Finset.mem_univ i))
  exact half_pos hcol_pos

private theorem dualVoronoi_coord_le_of_lt_upper {n : ℕ} {ℓ u xhat : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} {η : Fin n → ℝ} (hxhat : xhat ∈ bilsBox ℓ u)
    (hη : η ∈ bilsDualVoronoiRegion ℓ u R xhat) {i : Fin n} (hi : xhat i < u i) :
    η i ≤ bilsDualBoxRadius R i := by
  classical
  have hx_box := mem_bilsBox_iff.mp hxhat
  let x : Fin n → ℤ := xhat + Pi.single i 1
  have hx_mem : x ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun j => by
    by_cases hji : j = i
    · subst hji; simp only [x, Pi.add_apply, Pi.single_eq_same]; have := hx_box j; omega
    · simp only [x, Pi.add_apply, Pi.single_eq_of_ne hji, add_zero]; exact hx_box j
  have hsub : intVecToReal x - intVecToReal xhat = Pi.single i (1 : ℝ) := by
    rw [← intVecToReal_sub, show x - xhat = Pi.single i 1 from add_sub_cancel_left xhat _]
    ext j; by_cases hji : j = i <;> simp [hji]
  have hdot : (intVecToReal x - intVecToReal xhat) ⬝ᵥ η = η i := by
    rw [hsub]; simp [dotProduct, Pi.single_apply]
  have hcol : R *ᵥ (intVecToReal x - intVecToReal xhat) = fun k => R k i := by
    rw [hsub]; ext k; simp [mulVec, dotProduct, Pi.single_apply]
  have hle := (mem_bilsDualVoronoiRegion_iff.mp hη) x hx_mem
  rwa [hdot, hcol, ← bilsDualBoxRadius_def] at hle

private theorem neg_dualBoxRadius_le_dualVoronoi_coord_of_lt_lower {n : ℕ} {ℓ u xhat : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} {η : Fin n → ℝ} (hxhat : xhat ∈ bilsBox ℓ u)
    (hη : η ∈ bilsDualVoronoiRegion ℓ u R xhat) {i : Fin n} (hi : ℓ i < xhat i) :
    -bilsDualBoxRadius R i ≤ η i := by
  classical
  have hx_box := mem_bilsBox_iff.mp hxhat
  let x : Fin n → ℤ := xhat - Pi.single i 1
  have hx_mem : x ∈ bilsBox ℓ u := mem_bilsBox_iff.mpr fun j => by
    by_cases hji : j = i
    · subst hji; simp only [x, Pi.sub_apply, Pi.single_eq_same]; have := hx_box j; omega
    · simp only [x, Pi.sub_apply, Pi.single_eq_of_ne hji, sub_zero]; exact hx_box j
  have hsub : intVecToReal x - intVecToReal xhat = -Pi.single i (1 : ℝ) := by
    rw [← intVecToReal_sub, show x - xhat = -Pi.single i 1 from sub_sub_cancel_left xhat _]
    ext j; by_cases hji : j = i <;> simp [hji]
  have hdot : (intVecToReal x - intVecToReal xhat) ⬝ᵥ η = -η i := by
    rw [hsub, neg_dotProduct]; simp [dotProduct, Pi.single_apply]
  have hcol : R *ᵥ (intVecToReal x - intVecToReal xhat) = -(fun k => R k i) := by
    rw [hsub, mulVec_neg]; ext k; simp
  have hle := (mem_bilsDualVoronoiRegion_iff.mp hη) x hx_mem
  have hnorm : ‖WithLp.toLp 2 (R *ᵥ (intVecToReal x - intVecToReal xhat))‖ =
      ‖WithLp.toLp 2 (fun k => R k i)‖ := by
    rw [hcol, WithLp.toLp_neg, norm_neg]
  rw [hdot, hnorm, ← bilsDualBoxRadius_def] at hle
  linarith

/-- Pointwise inclusion of `\bar{\mathcal{S}}(\hat{x})` into the closed dual box
`\prod_{i=1}^n \mathrm{closure}(\hat{\mathcal{I}}_i(\hat{x}))` (Appendix E, lines 1548–1560). -/
theorem bilsDualVoronoiRegion_subset_closure_scaledBoxRoundingInterval {n : ℕ}
    {ℓ u xhat : Fin n → ℤ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_pos : ∀ i, 0 < R i i) (hlu : ∀ i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) :
    bilsDualVoronoiRegion ℓ u R xhat ⊆
      Set.pi Set.univ fun i =>
        closure (scaledBoxRoundingInterval ℓ u xhat (bilsDualBoxRadius R) i) := by
  intro η hη i _
  have hbx := (mem_bilsBox_iff.mp hxhat) i
  have ha_pos : 0 < bilsDualBoxRadius R i := bilsDualBoxRadius_pos hR_pos i
  dsimp only
  rw [scaledBoxRoundingInterval_def]
  split_ifs with hleft hright
  · rw [isClosed_Iic.closure_eq, mem_Iic]
    exact dualVoronoi_coord_le_of_lt_upper hxhat hη (hleft ▸ hlu i)
  · rw [closure_Ioi, mem_Ici]
    exact neg_dualBoxRadius_le_dualVoronoi_coord_of_lt_lower hxhat hη (hright ▸ hlu i)
  · rw [closure_Ioc (by linarith : -bilsDualBoxRadius R i ≠ bilsDualBoxRadius R i), mem_Icc]
    exact ⟨neg_dualBoxRadius_le_dualVoronoi_coord_of_lt_lower hxhat hη
        (lt_of_le_of_ne hbx.1 (Ne.symm hleft)),
      dualVoronoi_coord_le_of_lt_upper hxhat hη (lt_of_le_of_ne hbx.2 hright)⟩

/-- Measure-theoretic inclusion `\bar{\mathcal{S}}(\hat{x}) \subseteq \hat{\mathcal{I}}(\hat{x})`
almost everywhere with respect to Lebesgue measure on `ℝ^n` (Appendix E, lines 1548–1560). -/
theorem bilsDualVoronoiRegion_subset_scaledBoxRoundingInterval {n : ℕ}
    {ℓ u xhat : Fin n → ℤ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hlu : ∀ i, ℓ i < u i) (hxhat : xhat ∈ bilsBox ℓ u) :
    bilsDualVoronoiRegion ℓ u R xhat ≤ᵐ[volume]
      Set.pi Set.univ (scaledBoxRoundingInterval ℓ u xhat (bilsDualBoxRadius R)) := by
  let S_closed : Set (Fin n → ℝ) := Set.pi Set.univ fun i =>
    if xhat i = ℓ i then Iic (bilsDualBoxRadius R i)
    else if xhat i = u i then Ici (-bilsDualBoxRadius R i)
    else Icc (-bilsDualBoxRadius R i) (bilsDualBoxRadius R i)
  have hsub : bilsDualVoronoiRegion ℓ u R xhat ≤ᵐ[volume] S_closed :=
    ae_of_all _ fun η (hη : η ∈ bilsDualVoronoiRegion ℓ u R xhat) i _ => by
      have hbx := (mem_bilsBox_iff.mp hxhat) i
      dsimp only
      split_ifs with hleft hright
      · exact dualVoronoi_coord_le_of_lt_upper hxhat hη (hleft ▸ hlu i)
      · exact neg_dualBoxRadius_le_dualVoronoi_coord_of_lt_lower hxhat hη (hright ▸ hlu i)
      · exact ⟨neg_dualBoxRadius_le_dualVoronoi_coord_of_lt_lower hxhat hη
            (lt_of_le_of_ne hbx.1 (Ne.symm hleft)),
          dualVoronoi_coord_le_of_lt_upper hxhat hη (lt_of_le_of_ne hbx.2 hright)⟩
  have hae : S_closed =ᵐ[Measure.pi fun _ : Fin n => (volume : Measure ℝ)]
      Set.pi Set.univ (scaledBoxRoundingInterval ℓ u xhat (bilsDualBoxRadius R)) := by
    refine Measure.ae_eq_set_pi fun i _ => ?_
    rw [scaledBoxRoundingInterval_def]
    split_ifs
    · exact ae_of_all _ fun _ => Iff.rfl
    · exact Ioi_ae_eq_Ici.symm
    · exact Ioc_ae_eq_Icc.symm
  exact hsub.trans (hae.mono fun _ h hx => h.mp hx)

/-- Equation `\eqref{eq:pdbl}` in Appendix E (`\label{ss:pfPBLRUB}`): Dual-variable Gaussian
integral representation of `P_{\mathrm{D}}^{\mathrm{BL}}(\hat{x})` over
`\bar{\mathcal{S}}(\hat{x})` via `\eta = Rᵀ \xi`. -/
theorem detBILSSuccessProb_eq_dualVoronoi_integral {n : ℕ} {ℓ u : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    {σ : ℝ} (hσ : 0 < σ) {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL)
    {xhat : Fin n → ℤ} (hxhat : xhat ∈ bilsBox ℓ u) :
    detBILSSuccessProb R σ xBL xhat =
      (Rᵀ)⁻¹.det / (Real.sqrt (2 * Real.pi) * σ) ^ n *
        ∫ η in bilsDualVoronoiRegion ℓ u R xhat,
          Real.exp (-‖WithLp.toLp 2 ((Rᵀ)⁻¹ *ᵥ η)‖ ^ 2 / (2 * σ ^ 2)) := by
  have hunit : IsUnit R.det := isUnit_det_of_blockTriangular hR hR_pos
  have hunitT : IsUnit Rᵀ.det := R.isUnit_det_transpose hunit
  rcases (Rᵀ.isUnit_iff_isUnit_det.mpr hunitT).nonempty_invertible with ⟨_⟩
  have hdet_inv : 0 < (Rᵀ)⁻¹.det := det_transpose_inv_pos hR hR_pos
  rw [detBILSSuccessProb_eq_integral hunit hσ hBL hxhat]
  have hset : bilsVoronoiRegion ℓ u R xhat =
      {ξ : Fin n → ℝ | ((Rᵀ)⁻¹)⁻¹ *ᵥ ξ ∈ bilsDualVoronoiRegion ℓ u R xhat} := by
    ext ξ
    rw [mem_bilsVoronoiRegion_iff, mem_ofPred_eq, Matrix.inv_inv_of_invertible,
      mem_bilsDualVoronoiRegion_iff]
    refine forall₂_congr fun x _ => ?_
    rw [le_div_iff₀ zero_lt_two, mul_comm]
  rw [hset, setIntegral_preimage_mulVec_inv hdet_inv (bilsDualVoronoiRegion ℓ u R xhat)]
  ring

private theorem integrable_exp_neg_norm_transpose_inv_mulVec_sq_div {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable
      (fun η : Fin n → ℝ => Real.exp (-‖WithLp.toLp 2 ((Rᵀ)⁻¹ *ᵥ η)‖ ^ 2 / (2 * σ ^ 2)))
      (volume : Measure (Fin n → ℝ)) := by
  have hdet_inv : 0 < (Rᵀ)⁻¹.det := det_transpose_inv_pos hR hR_pos
  have huniv := gaussianVecMeasure_real_eq_integral (n := n) hσ Set.univ
  rw [probReal_univ] at huniv
  have hpre : {v : Fin n → ℝ | ((Rᵀ)⁻¹)⁻¹ *ᵥ v ∈ (Set.univ : Set (Fin n → ℝ))} = Set.univ := rfl
  have hchg := setIntegral_preimage_mulVec_inv hdet_inv Set.univ
    (fun v => Real.exp (-‖WithLp.toLp 2 v‖ ^ 2 / (2 * σ ^ 2)))
  rw [hpre] at hchg
  rw [hchg, Measure.restrict_univ] at huniv
  by_contra hnot
  rw [integral_undef hnot, mul_zero, mul_zero] at huniv
  exact one_ne_zero huniv

/-- Inequality `\eqref{e:pdbu_ine}` in Appendix E (`\label{ss:pfPBLRUB}`): Dual-box integral upper
bound on `P_{\mathrm{D}}^{\mathrm{BL}}(\hat{x})`. -/
theorem detBILSSuccessProb_le_dualBox_integral {n : ℕ} {ℓ u : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    {σ : ℝ} (hσ : 0 < σ) (hlu : ∀ i, ℓ i < u i)
    {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL)
    {xhat : Fin n → ℤ} (hxhat : xhat ∈ bilsBox ℓ u) :
    detBILSSuccessProb R σ xBL xhat ≤
      (Rᵀ)⁻¹.det / (Real.sqrt (2 * Real.pi) * σ) ^ n *
        ∫ η in Set.pi Set.univ (scaledBoxRoundingInterval ℓ u xhat (bilsDualBoxRadius R)),
          Real.exp (-‖WithLp.toLp 2 ((Rᵀ)⁻¹ *ᵥ η)‖ ^ 2 / (2 * σ ^ 2)) := by
  have hdet_inv : 0 < (Rᵀ)⁻¹.det := det_transpose_inv_pos hR hR_pos
  rw [detBILSSuccessProb_eq_dualVoronoi_integral hR hR_pos hσ hBL hxhat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set
    (integrable_exp_neg_norm_transpose_inv_mulVec_sq_div hR hR_pos hσ).integrableOn
    (ae_of_all _ fun _ => Real.exp_nonneg _)
    (bilsDualVoronoiRegion_subset_scaledBoxRoundingInterval hlu hxhat)

/-! ### 3. Theorem 8 (`\label{t:PBLRUB}`): BILS upper bound `\mu^{\mathrm{BL}}` -/

/-- The closed-form upper bound `\mu^{\mathrm{BL}}` on `P_{\mathrm{R}}^{\mathrm{BL}}` from
Theorem 8 (`\label{t:PBLRUB}`, `\eqref{e:PBLRUB}`). -/
def bilsUpperBoundMu {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) : ℝ :=
  ∏ i : Fin n, (boxWeightAlpha ℓ u i +
    boxWeightBeta ℓ u i * phiSigma σ (‖WithLp.toLp 2 (fun k => R k i)‖ ^ 2 / R i i))

theorem bilsUpperBoundMu_def {n : ℕ} (ℓ u : Fin n → ℤ) (R : Matrix (Fin n) (Fin n) ℝ)
    (σ : ℝ) :
    bilsUpperBoundMu ℓ u R σ =
      ∏ i : Fin n, (boxWeightAlpha ℓ u i +
        boxWeightBeta ℓ u i * phiSigma σ (‖WithLp.toLp 2 (fun k => R k i)‖ ^ 2 / R i i)) := rfl

private theorem exp_neg_norm_mulVec_sq_div_eq_smul_matrix {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (η : Fin n → ℝ) :
    Real.exp (-‖WithLp.toLp 2 (M *ᵥ η)‖ ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-‖WithLp.toLp 2 (((Real.sqrt 2 * σ)⁻¹ • M) *ᵥ η)‖ ^ 2) := by
  congr 1
  rw [smul_mulVec, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.mul_sum, inv_pow, mul_pow, Real.sq_sqrt zero_le_two]
  ring

private theorem det_transpose_inv_div_sqrt_two_pi_mul_pow_eq_prod {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular id) (σ : ℝ) :
    (Rᵀ)⁻¹.det / (Real.sqrt (2 * Real.pi) * σ) ^ n =
      ∏ i : Fin n, (R i i)⁻¹ / (Real.sqrt (2 * Real.pi) * σ) := by
  have hpow : (∏ _i : Fin n, (Real.sqrt (2 * Real.pi) * σ)) =
      (Real.sqrt (2 * Real.pi) * σ) ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [det_transpose_inv_eq_prod hR, ← hpow, Finset.prod_div_distrib]

/-- **Theorem 8** (`\label{t:PBLRUB}`, `\eqref{e:PBLRUB}`, Appendix E `\label{ss:pfPBLRUB}`):
For `\hat{x}` uniformly distributed over `\mathcal{B}` independent of `\tilde{v} \sim
\mathcal{N}(0, \sigma^2 I_n)` and any BILS solution `x^{\mathrm{BL}}`,
`P_{\mathrm{R}}^{\mathrm{BL}} \le \mu^{\mathrm{BL}}`. -/
theorem randBILSSuccessProb_le_bilsUpperBoundMu {n : ℕ} {ℓ u : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.BlockTriangular id) (hR_pos : ∀ i, 0 < R i i)
    {σ : ℝ} (hσ : 0 < σ) (hlu : ∀ i, ℓ i < u i)
    {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL) :
    randBILSSuccessProb ℓ u R σ xBL ≤ bilsUpperBoundMu ℓ u R σ := by
  have hle : ∀ i, ℓ i ≤ u i := fun i => (hlu i).le
  have hdet_inv : 0 < (Rᵀ)⁻¹.det := det_transpose_inv_pos hR hR_pos
  have hprod_nn : 0 ≤ (∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ))⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun i _ => by
      have := hlu i; exact_mod_cast (by omega : (0 : ℤ) ≤ u i - ℓ i + 1))
  rw [randBILSSuccessProb_eq_sum_detBILSSuccessProb hle R σ hBL]
  have hstep1 : (∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ))⁻¹ *
        ∑ xbar ∈ bilsFinbox ℓ u, detBILSSuccessProb R σ xBL xbar ≤
      (Rᵀ)⁻¹.det / (Real.sqrt (2 * Real.pi) * σ) ^ n *
        ∑ b : Fin n → Bool,
          (∏ i : Fin n, if b i then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) *
            ∫ η in Set.pi Set.univ (fun i => symmChoiceInterval (bilsDualBoxRadius R i) (b i)),
              Real.exp (-‖WithLp.toLp 2 ((Rᵀ)⁻¹ *ᵥ η)‖ ^ 2 / (2 * σ ^ 2)) := by
    have hsum_le : (∑ xbar ∈ bilsFinbox ℓ u, detBILSSuccessProb R σ xBL xbar) ≤
        ∑ xbar ∈ bilsFinbox ℓ u,
          (Rᵀ)⁻¹.det / (Real.sqrt (2 * Real.pi) * σ) ^ n *
            ∫ η in Set.pi Set.univ (scaledBoxRoundingInterval ℓ u xbar (bilsDualBoxRadius R)),
              Real.exp (-‖WithLp.toLp 2 ((Rᵀ)⁻¹ *ᵥ η)‖ ^ 2 / (2 * σ ^ 2)) :=
      Finset.sum_le_sum fun xbar hxbar =>
        detBILSSuccessProb_le_dualBox_integral hR hR_pos hσ hlu hBL
          (mem_bilsBox_iff.mpr (mem_bilsFinbox_iff.mp hxbar))
    refine (mul_le_mul_of_nonneg_left hsum_le hprod_nn).trans_eq ?_
    rw [← Finset.mul_sum, ← mul_assoc,
      mul_comm (∏ i : Fin n, ((u i - ℓ i + 1 : ℤ) : ℝ))⁻¹, mul_assoc,
      sum_bilsFinbox_setIntegral_scaledBoxRoundingInterval_eq hlu (bilsDualBoxRadius_nonneg R)
        (integrable_exp_neg_norm_transpose_inv_mulVec_sq_div hR hR_pos hσ)]
  refine hstep1.trans ?_
  let L : Matrix (Fin n) (Fin n) ℝ := (Real.sqrt 2 * σ)⁻¹ • (Rᵀ)⁻¹
  have hL_tri : Lᵀ.BlockTriangular id := by
    have htri := blockTriangular_transpose_inv_transpose hR hR_pos
    intro i j hij
    change (Real.sqrt 2 * σ)⁻¹ * ((Rᵀ)⁻¹)ᵀ i j = 0
    rw [htri hij, mul_zero]
  have hL_diag : ∀ i, 0 < L i i := fun i => by
    change 0 < (Real.sqrt 2 * σ)⁻¹ * (Rᵀ)⁻¹ i i
    have := transpose_inv_diag_pos hR hR_pos i
    positivity
  simp_rw [exp_neg_norm_mulVec_sq_div_eq_smul_matrix (Rᵀ)⁻¹ σ]
  have hstep2 : (∑ b : Fin n → Bool,
        (∏ i : Fin n, if b i then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) *
          ∫ η in Set.pi Set.univ (fun i => symmChoiceInterval (bilsDualBoxRadius R i) (b i)),
            Real.exp (-‖WithLp.toLp 2 (L *ᵥ η)‖ ^ 2)) ≤
      ∑ b : Fin n → Bool,
        (∏ i : Fin n, if b i then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) *
          ∏ i : Fin n,
            ∫ t in symmChoiceInterval (bilsDualBoxRadius R i) (b i),
              Real.exp (-(L i i ^ 2 * t ^ 2)) := by
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (integral_exp_neg_norm_lowerTriangular_le_prod_choice hL_tri hL_diag
        (bilsDualBoxRadius_pos hR_pos) b) ?_
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs
    · exact (boxWeightBeta_pos (hlu i)).le
    · exact (boxWeightAlpha_pos (hlu i)).le
  refine (mul_le_mul_of_nonneg_left hstep2 (by positivity)).trans_eq ?_
  rw [det_transpose_inv_div_sqrt_two_pi_mul_pow_eq_prod hR σ, Finset.mul_sum]
  have hterm : ∀ b : Fin n → Bool,
      (∏ i : Fin n, (R i i)⁻¹ / (Real.sqrt (2 * Real.pi) * σ)) *
        ((∏ i : Fin n, if b i then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) *
          ∏ i : Fin n,
            ∫ t in symmChoiceInterval (bilsDualBoxRadius R i) (b i),
              Real.exp (-(L i i ^ 2 * t ^ 2))) =
        ∏ i : Fin n,
          (if b i then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) *
            (if b i then phiSigma σ (‖WithLp.toLp 2 (fun k => R k i)‖ ^ 2 / R i i) else 1) := by
    intro b
    rw [← mul_assoc, mul_comm (∏ i : Fin n, (R i i)⁻¹ / (Real.sqrt (2 * Real.pi) * σ)),
      mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    have hLi : ∀ t : ℝ,
        -(L i i ^ 2 * t ^ 2) = -(((R i i)⁻¹ / (Real.sqrt 2 * σ)) ^ 2 * t ^ 2) := fun t => by
      change -(((Real.sqrt 2 * σ)⁻¹ * (Rᵀ)⁻¹ i i) ^ 2 * t ^ 2) = _
      rw [transpose_inv_apply_diag hR hR_pos i]
      ring
    simp_rw [hLi]
    have h1D := mul_setIntegral_symmChoiceInterval_exp_eq hσ (inv_pos.mpr (hR_pos i))
      (bilsDualBoxRadius_nonneg R i) (b i)
    have hrad : 2 * bilsDualBoxRadius R i * (R i i)⁻¹ =
        ‖WithLp.toLp 2 (fun k => R k i)‖ ^ 2 / R i i := by
      rw [bilsDualBoxRadius_def]; ring
    rw [hrad] at h1D
    exact h1D
  simp_rw [hterm]
  have hprod_sum := Fintype.prod_sum fun (i : Fin n) (b : Bool) =>
    (if b then boxWeightBeta ℓ u i else boxWeightAlpha ℓ u i) *
      (if b then phiSigma σ (‖WithLp.toLp 2 (fun k => R k i)‖ ^ 2 / R i i) else 1)
  rw [← hprod_sum, bilsUpperBoundMu_def]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-! ### 4. Section III-B (`\label{s:PBBBL}`): Diagonal-matrix tightness -/

private theorem blockTriangular_of_isDiag {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_diag : R.IsDiag) : R.BlockTriangular id :=
  fun _ _ hij => hR_diag hij.ne'

private theorem norm_col_sq_of_isDiag {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_diag : R.IsDiag) (i : Fin n) :
    ‖WithLp.toLp 2 (fun k => R k i)‖ ^ 2 = R i i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
  · simp [Real.norm_eq_abs]
  · intro k _ hki
    change ‖R k i‖ ^ 2 = 0
    rw [hR_diag hki, norm_zero, sq_eq_zero_iff.mpr rfl]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

/-- When `R` is diagonal with positive diagonal entries, `\|R e_i\|_2^2 / r_{ii} = r_{ii}`, so
`\mu^{\mathrm{BL}} = \prod_{i=1}^n (\alpha_i + \beta_i \phi_\sigma(r_{ii}))`. -/
theorem bilsUpperBoundMu_eq_prod_of_isDiag {n : ℕ} (ℓ u : Fin n → ℤ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR_diag : R.IsDiag) (hR_pos : ∀ i, 0 < R i i) (σ : ℝ) :
    bilsUpperBoundMu ℓ u R σ =
      ∏ i : Fin n, (boxWeightAlpha ℓ u i + boxWeightBeta ℓ u i * phiSigma σ (R i i)) := by
  rw [bilsUpperBoundMu_def]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_col_sq_of_isDiag hR_diag i, sq, mul_div_cancel_right₀ (R i i) (hR_pos i).ne']

/-- Section III-B (`\label{s:PBBBL}`, line 926): When `R` is diagonal, the upper bound
`\mu^{\mathrm{BL}}` in Theorem 8 coincides with `P_{\mathrm{R}}^{\mathrm{BB}}`. -/
theorem bilsUpperBoundMu_eq_randBoxBabaiSuccessProb_of_isDiag {n : ℕ} {ℓ u : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR_diag : R.IsDiag) (hR_pos : ∀ i, 0 < R i i)
    {σ : ℝ} (hσ : 0 < σ) (hlu : ∀ i, ℓ i < u i) :
    bilsUpperBoundMu ℓ u R σ = randBoxBabaiSuccessProb ℓ u R σ := by
  rw [bilsUpperBoundMu_eq_prod_of_isDiag ℓ u hR_diag hR_pos σ,
    randBoxBabaiSuccessProb_eq_prod (blockTriangular_of_isDiag hR_diag) hR_pos hσ hlu]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [boxWeightAlpha_def, boxWeightBeta_def]
  ring

/-- Section III-B (`\label{s:PBBBL}`, line 927): When `R` is diagonal, inequality `\eqref{e:PBBBL}`
(`P_{\mathrm{R}}^{\mathrm{BB}} \le P_{\mathrm{R}}^{\mathrm{BL}}`) holds with equality:
`P_{\mathrm{R}}^{\mathrm{BL}} = P_{\mathrm{R}}^{\mathrm{BB}}`. -/
theorem randBILSSuccessProb_eq_randBoxBabaiSuccessProb_of_isDiag {n : ℕ} {ℓ u : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR_diag : R.IsDiag) (hR_pos : ∀ i, 0 < R i i)
    {σ : ℝ} (hσ : 0 < σ) (hlu : ∀ i, ℓ i < u i)
    {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL) :
    randBILSSuccessProb ℓ u R σ xBL = randBoxBabaiSuccessProb ℓ u R σ := by
  apply le_antisymm
  · exact (randBILSSuccessProb_le_bilsUpperBoundMu
      (blockTriangular_of_isDiag hR_diag) hR_pos hσ hlu hBL).trans_eq
      (bilsUpperBoundMu_eq_randBoxBabaiSuccessProb_of_isDiag hR_diag hR_pos hσ hlu)
  · exact randBoxBabaiSuccessProb_le_randBILSSuccessProb (fun i => (hlu i).le) R hσ hBL

/-- Section III-B (`\label{s:PBBBL}`, lines 926–927): When `R` is diagonal, Theorem 8 holds with
equality (`P_{\mathrm{R}}^{\mathrm{BL}} = \mu^{\mathrm{BL}}`). -/
theorem randBILSSuccessProb_eq_bilsUpperBoundMu_of_isDiag {n : ℕ} {ℓ u : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR_diag : R.IsDiag) (hR_pos : ∀ i, 0 < R i i)
    {σ : ℝ} (hσ : 0 < σ) (hlu : ∀ i, ℓ i < u i)
    {xBL : (Fin n → ℝ) → (Fin n → ℤ)} (hBL : IsBILSSolution ℓ u R xBL) :
    randBILSSuccessProb ℓ u R σ xBL = bilsUpperBoundMu ℓ u R σ := by
  rw [randBILSSuccessProb_eq_randBoxBabaiSuccessProb_of_isDiag hR_diag hR_pos hσ hlu hBL,
    bilsUpperBoundMu_eq_randBoxBabaiSuccessProb_of_isDiag hR_diag hR_pos hσ hlu]

private theorem inv_isDiag_of_isDiag {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_diag : R.IsDiag) (hR_pos : ∀ i, 0 < R i i) : R⁻¹.IsDiag := by
  intro i j hij
  have htri_upper : R⁻¹.BlockTriangular id :=
    blockTriangular_inv_of_pos_diag (blockTriangular_of_isDiag hR_diag) hR_pos
  have htri_lower : (Rᵀ)⁻¹.BlockTriangular id :=
    blockTriangular_inv_of_pos_diag (blockTriangular_of_isDiag hR_diag.transpose) hR_pos
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [← Matrix.transpose_transpose R⁻¹, Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
    exact htri_lower hlt
  · exact htri_upper hgt

private theorem bilsRealLS_apply_of_isDiag {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_diag : R.IsDiag) (hR_pos : ∀ i, 0 < R i i) (ytilde : Fin n → ℝ) (i : Fin n) :
    bilsRealLS R ytilde i = ytilde i / R i i := by
  have hinv_diag := inv_isDiag_of_isDiag hR_diag hR_pos
  rw [bilsRealLS_apply, mulVec, dotProduct, Finset.sum_eq_single i]
  · rw [inv_apply_diag_of_blockTriangular (blockTriangular_of_isDiag hR_diag) hR_pos i,
      inv_mul_eq_div]
  · intro j _ hji; rw [hinv_diag hji.symm, zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

private theorem babaiCoord_eq_div_of_isDiag {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR_diag : R.IsDiag) (ytilde : Fin n → ℝ) (x : Fin n → ℤ) (i : Fin n) :
    babaiCoord R ytilde x i = ytilde i / R i i := by
  rw [babaiCoord_def]
  have hsum : ∑ j ∈ Finset.Ioi i, R i j * (x j : ℝ) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [hR_diag (Finset.mem_Ioi.mp hj).ne, zero_mul]
  rw [hsum, sub_zero]

/-- Section III-B (`\label{s:PBBBL}`, line 928): When `R` is diagonal with positive diagonal
entries, the box-constrained Babai detector `x^{\mathrm{BB}}` coincides with the box-constrained
rounding detector `x^{\mathrm{BR}}`. -/
theorem boxBabaiDetector_eq_boxRoundingDetector_of_isDiag {n : ℕ} (ℓ u : Fin n → ℤ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR_diag : R.IsDiag) (hR_pos : ∀ i, 0 < R i i) :
    boxBabaiDetector ℓ u R = boxRoundingDetector ℓ u R := by
  ext ytilde i
  rw [boxBabaiDetector_apply, boxRoundingDetector_apply,
    babaiCoord_eq_div_of_isDiag hR_diag ytilde _ i,
    bilsRealLS_apply_of_isDiag hR_diag hR_pos ytilde i]

private theorem sq_sub_boxClampInt_roundNearestInt_le {l u z : ℤ}
    (h : z ∈ Set.Icc l u) (d : ℝ) :
    (d - (boxClampInt l u (roundNearestInt d) : ℝ)) ^ 2 ≤ (d - (z : ℝ)) ^ 2 := by
  rcases h with ⟨hlz, hzu⟩
  have hlz_r : (l : ℝ) ≤ (z : ℝ) := by exact_mod_cast hlz
  have hzu_r : (z : ℝ) ≤ (u : ℝ) := by exact_mod_cast hzu
  rw [boxClampInt_def]
  split_ifs with h₁ h₂
  · have hd : d ≤ (l : ℝ) - 1 / 2 := roundNearestInt_lt_iff.mp h₁
    nlinarith
  · set m := roundNearestInt d
    have hm : (m : ℝ) - 1 / 2 < d ∧ d ≤ (m : ℝ) + 1 / 2 := roundNearestInt_eq_iff.mp rfl
    rcases lt_trichotomy z m with hlt | rfl | hgt
    · have hzm : (z : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · exact le_rfl
    · have hmz : (m : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  · have hu : u < roundNearestInt d := not_le.mp h₂
    have hd : (u : ℝ) + 1 / 2 < d := lt_roundNearestInt_iff.mp hu
    nlinarith

/-- Section III-B (`\label{s:PBBBL}`, line 928): When `R` is diagonal with positive diagonal
entries, the box-constrained Babai detector `x^{\mathrm{BB}}` is an exact BILS solution
(`x^{\mathrm{BB}} = x^{\mathrm{BL}}`). -/
theorem isBILSSolution_boxBabaiDetector_of_isDiag {n : ℕ} {ℓ u : Fin n → ℤ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR_diag : R.IsDiag) (hR_pos : ∀ i, 0 < R i i)
    (hlu : ∀ i, ℓ i ≤ u i) :
    IsBILSSolution ℓ u R (boxBabaiDetector ℓ u R) := by
  refine ⟨measurable_boxBabaiDetector ℓ u R, fun ytilde => ⟨?_, fun x hx => ?_⟩⟩
  · rw [mem_bilsBox_iff]
    intro i
    rw [boxBabaiDetector_apply]
    exact boxClampInt_mem_Icc (hlu i) _
  · rw [qrBilsObjective_def, qrBilsObjective_def, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ => ?_
    have hmul : ∀ w : Fin n → ℤ, (R *ᵥ intVecToReal w) i = R i i * (w i : ℝ) := fun w => by
      rw [mulVec, dotProduct, Finset.sum_eq_single i]
      · rfl
      · intro j _ hji; rw [hR_diag hji.symm, zero_mul]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    simp only [Pi.sub_apply, hmul, Real.norm_eq_abs, sq_abs]
    rw [boxBabaiDetector_apply, babaiCoord_eq_div_of_isDiag hR_diag ytilde _ i]
    have hne : R i i ≠ 0 := (hR_pos i).ne'
    have hfac : ∀ z : ℤ, (ytilde i - R i i * (z : ℝ)) ^ 2 =
        R i i ^ 2 * (ytilde i / R i i - (z : ℝ)) ^ 2 := fun z => by
      field_simp
    rw [hfac, hfac]
    exact mul_le_mul_of_nonneg_left
      (sq_sub_boxClampInt_roundNearestInt_le ((mem_bilsBox_iff.mp hx) i) (ytilde i / R i i))
      (sq_nonneg (R i i))

end Papers.arxiv_2108_00492
