module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Chia Michael Yeh, Yan Zheng, Junpeng
   Wang, Huiyuan Chen, Zhongfang Zhuang, Wei Zhang, Eamonn Keogh, "Error-bounded Approximate
   Time Series Joins Using Compact Dictionary Representations of Time Series", arXiv:2112.12965,
   https://arxiv.org/abs/2112.12965. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12965.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance and Similarity Measures for Time Series

This module formalizes the two primary subsequence comparison measures discussed in Section 2.1
(`main.tex:177-178, 261`) of Yeh et al. (`arXiv:2112.12965`):
* the `$z$-normalized Euclidean distance` `zNormDist`, and
* the `Pearson correlation coefficient` `pearsonCorr`.

## Main definitions

* `constSeries`: constant time series of length `m` with value `c`.
* `seriesMean`, `seriesCentered`, `seriesVar`, `seriesStd`: empirical mean, centered vector,
  variance, and standard deviation of a length-`m` time series.
* `zNormalize`: `$z$-normalization` map on `TimeSeries m`.
* `zNormDist`: `$z$-normalized Euclidean distance` `‖zNormalize x - zNormalize y‖`.
* `pearsonCorr`: Pearson correlation coefficient between length-`m` subsequences.

## Main results

* `zNormDist_nonneg`, `zNormDist_self`, `zNormDist_comm`, `zNormDist_triangle`: `zNormDist`
  satisfies all pseudometric axioms on `TimeSeries m`.
* `zNormalize_affine`: positive affine invariance `zNormalize (a • x + constSeries m b) =
  zNormalize x` for `0 < a` and `0 < m`.
* `pearsonCorr_abs_le_one`: Cauchy-Schwarz bound `|pearsonCorr x y| ≤ 1`.
* `zNormDist_sq_eq_pearsonCorr`, `zNormDist_eq_sqrt_pearsonCorr`: exact identity
  `zNormDist x y = √(2 * m * (1 - pearsonCorr x y))` for non-constant subsequences.
* `pearsonCorr_le_iff_zNormDist_ge`: exact order-reversing equivalence between Pearson
  correlation similarity and `$z$-normalized` Euclidean distance.
-/

public section

namespace Papers.arxiv_2112_12965

open scoped RealInnerProductSpace

/-- Constant time series of length `m` with every coordinate equal to `c`. -/
def constSeries (m : ℕ) (c : ℝ) : TimeSeries m :=
  WithLp.toLp 2 fun _ : Fin m ↦ c

/-- Coordinate evaluation of `constSeries`. -/
@[simp]
theorem constSeries_apply (m : ℕ) (c : ℝ) (k : Fin m) :
    constSeries m c k = c := by
  rfl

/-- Arithmetic mean `μ(x) = (1/m) ∑_k x_k` of a length-`m` time series. -/
noncomputable def seriesMean {m : ℕ} (x : TimeSeries m) : ℝ :=
  (∑ k : Fin m, x k) / m

/-- Explicit sum formula for `seriesMean`. -/
theorem seriesMean_eq_sum_div {m : ℕ} (x : TimeSeries m) :
    seriesMean x = (∑ k : Fin m, x k) / m := by
  rfl

/-- Mean-centered time series `x - μ(x) · 1`. -/
noncomputable def seriesCentered {m : ℕ} (x : TimeSeries m) : TimeSeries m :=
  x - constSeries m (seriesMean x)

/-- Coordinate evaluation of `seriesCentered`. -/
@[simp]
theorem seriesCentered_apply {m : ℕ} (x : TimeSeries m) (k : Fin m) :
    seriesCentered x k = x k - seriesMean x := by
  rfl

/-- Population variance `σ(x)^2 = (1/m) ∑_k (x_k - μ(x))^2` of a length-`m` time series. -/
noncomputable def seriesVar {m : ℕ} (x : TimeSeries m) : ℝ :=
  (∑ k : Fin m, (x k - seriesMean x) ^ 2) / m

/-- Explicit sum formula for `seriesVar`. -/
theorem seriesVar_eq_sum_div {m : ℕ} (x : TimeSeries m) :
    seriesVar x = (∑ k : Fin m, (x k - seriesMean x) ^ 2) / m := by
  rfl

/-- Population standard deviation `σ(x) = √(σ(x)^2)` of a length-`m` time series. -/
noncomputable def seriesStd {m : ℕ} (x : TimeSeries m) : ℝ :=
  Real.sqrt (seriesVar x)

/-- Square-root formula for `seriesStd`. -/
theorem seriesStd_eq_sqrt {m : ℕ} (x : TimeSeries m) :
    seriesStd x = Real.sqrt (seriesVar x) := by
  rfl

/-- The `$z$-normalization` `z(x) = (x - μ(x)·1) / σ(x)` of a length-`m` time series
(defaulting to `0` when `σ(x) = 0`). -/
noncomputable def zNormalize {m : ℕ} (x : TimeSeries m) : TimeSeries m :=
  (seriesStd x)⁻¹ • seriesCentered x

/-- Coordinate evaluation of `zNormalize`. -/
@[simp]
theorem zNormalize_apply {m : ℕ} (x : TimeSeries m) (k : Fin m) :
    zNormalize x k = (x k - seriesMean x) / seriesStd x := by
  simp [zNormalize, div_eq_inv_mul]

/-- The `$z$-normalized Euclidean distance` `d_z(x, y) = ‖z(x) - z(y)‖_2`
(`main.tex:177`). -/
noncomputable def zNormDist {m : ℕ} (x y : TimeSeries m) : ℝ :=
  dist (zNormalize x) (zNormalize y)

/-- The Pearson correlation coefficient
`ρ(x, y) = ((1/m) ∑_k (x_k - μ(x))(y_k - μ(y))) / (σ(x) σ(y))`
(`main.tex:178, 261`). -/
noncomputable def pearsonCorr {m : ℕ} (x y : TimeSeries m) : ℝ :=
  ((∑ k : Fin m, (x k - seriesMean x) * (y k - seriesMean y)) / m) /
    (seriesStd x * seriesStd y)

/-- Explicit sum formula for `pearsonCorr`. -/
theorem pearsonCorr_eq_sum_div {m : ℕ} (x y : TimeSeries m) :
    pearsonCorr x y =
      ((∑ k : Fin m, (x k - seriesMean x) * (y k - seriesMean y)) / m) /
        (seriesStd x * seriesStd y) := by
  rfl

/-! ### Basic variance, standard deviation, and normalization lemmas -/

/-- `seriesVar x` is nonnegative. -/
theorem seriesVar_nonneg {m : ℕ} (x : TimeSeries m) : 0 ≤ seriesVar x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg m)

/-- `seriesStd x` is nonnegative. -/
theorem seriesStd_nonneg {m : ℕ} (x : TimeSeries m) : 0 ≤ seriesStd x :=
  Real.sqrt_nonneg _

/-- Squaring `seriesStd x` recovers `seriesVar x`. -/
theorem seriesStd_sq {m : ℕ} (x : TimeSeries m) : seriesStd x ^ 2 = seriesVar x :=
  Real.sq_sqrt (seriesVar_nonneg x)

/-- Positive standard deviation implies positive length `0 < m`. -/
theorem pos_of_seriesStd_pos {m : ℕ} {x : TimeSeries m} (hx : 0 < seriesStd x) : 0 < m := by
  by_contra hm
  have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
  subst hm0
  simp [seriesStd, seriesVar] at hx

/-- Squared Euclidean norm of `seriesCentered x` equals `m * seriesVar x`. -/
theorem norm_seriesCentered_sq {m : ℕ} (x : TimeSeries m) (hm : 0 < m) :
    ‖seriesCentered x‖ ^ 2 = (m : ℝ) * seriesVar x := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, seriesCentered_apply, seriesVar]
  field_simp [hmR]

/-- Squared Euclidean norm of `zNormalize x` equals `m` for any non-constant time series. -/
theorem norm_zNormalize_sq {m : ℕ} {x : TimeSeries m} (hx : 0 < seriesStd x) :
    ‖zNormalize x‖ ^ 2 = m := by
  have hm : 0 < m := pos_of_seriesStd_pos hx
  have hσ : seriesStd x ≠ 0 := hx.ne'
  rw [zNormalize, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx, mul_pow,
    norm_seriesCentered_sq x hm, ← seriesStd_sq x]
  field_simp [hσ]

/-- Euclidean norm of `zNormalize x` equals `√m` for any non-constant time series. -/
theorem norm_zNormalize {m : ℕ} {x : TimeSeries m} (hx : 0 < seriesStd x) :
    ‖zNormalize x‖ = Real.sqrt m := by
  rw [← Real.sqrt_sq (norm_nonneg (zNormalize x)), norm_zNormalize_sq hx]

/-- The mean of a `$z$-normalized` non-constant time series is `0`. -/
theorem seriesMean_zNormalize {m : ℕ} {x : TimeSeries m} (hx : 0 < seriesStd x) :
    seriesMean (zNormalize x) = 0 := by
  have hm : 0 < m := pos_of_seriesStd_pos hx
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp only [seriesMean, zNormalize_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hmR, sub_self, zero_div, zero_div]

/-- The mean of `a • x + constSeries m b` is `a * seriesMean x + b` when `0 < m`. -/
theorem seriesMean_affine {m : ℕ} (hm : 0 < m) (x : TimeSeries m) (a b : ℝ) :
    seriesMean (a • x + constSeries m b) = a * seriesMean x + b := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp only [seriesMean, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, constSeries_apply,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hmR]

/-- Positive affine transformations preserve `$z$-normalization`. -/
theorem zNormalize_affine {m : ℕ} (hm : 0 < m) (x : TimeSeries m) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    zNormalize (a • x + constSeries m b) = zNormalize x := by
  have hmean := seriesMean_affine hm x a b
  have hvar : seriesVar (a • x + constSeries m b) = a ^ 2 * seriesVar x := by
    simp only [seriesVar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, constSeries_apply, hmean]
    have hterm : ∀ k : Fin m, (a * x k + b - (a * seriesMean x + b)) ^ 2 =
        a ^ 2 * (x k - seriesMean x) ^ 2 := fun k ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, mul_div_assoc]
  have hstd : seriesStd (a • x + constSeries m b) = a * seriesStd x := by
    rw [seriesStd, hvar, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, seriesStd]
  ext k
  simp only [zNormalize_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, constSeries_apply,
    hmean, hstd]
  have hnum : a * x k + b - (a * seriesMean x + b) = a * (x k - seriesMean x) := by ring
  rw [hnum, mul_div_mul_left _ _ ha.ne']

/-! ### Pseudometric axioms for `zNormDist` -/

/-- `zNormDist` is nonnegative. -/
theorem zNormDist_nonneg {m : ℕ} (x y : TimeSeries m) : 0 ≤ zNormDist x y :=
  dist_nonneg

/-- `zNormDist x x = 0`. -/
@[simp]
theorem zNormDist_self {m : ℕ} (x : TimeSeries m) : zNormDist x x = 0 :=
  dist_self _

/-- `zNormDist` is symmetric. -/
theorem zNormDist_comm {m : ℕ} (x y : TimeSeries m) : zNormDist x y = zNormDist y x :=
  dist_comm _ _

/-- `zNormDist` satisfies the triangle inequality. -/
theorem zNormDist_triangle {m : ℕ} (x y z : TimeSeries m) :
    zNormDist x z ≤ zNormDist x y + zNormDist y z :=
  dist_triangle _ _ _

/-- `zNormDist` is invariant under positive affine scaling of its arguments. -/
theorem zNormDist_affine {m : ℕ} (hm : 0 < m) (x y : TimeSeries m)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (b₁ b₂ : ℝ) :
    zNormDist (a₁ • x + constSeries m b₁) (a₂ • y + constSeries m b₂) = zNormDist x y := by
  simp only [zNormDist, zNormalize_affine hm x ha₁ b₁, zNormalize_affine hm y ha₂ b₂]

/-! ### Pearson correlation and exact identity with `zNormDist` -/

/-- `pearsonCorr x y` equals the normalized inner product `⟪z(x), z(y)⟫ / m`. -/
theorem pearsonCorr_eq_inner_zNormalize_div {m : ℕ} (x y : TimeSeries m) :
    pearsonCorr x y = inner ℝ (zNormalize x) (zNormalize y) / m := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, zNormalize_apply, pearsonCorr]
  have hsum : ∑ k : Fin m, (y k - seriesMean y) / seriesStd y *
      ((x k - seriesMean x) / seriesStd x) =
      (∑ k : Fin m, (x k - seriesMean x) * (y k - seriesMean y)) /
        (seriesStd x * seriesStd y) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- `pearsonCorr` is symmetric. -/
theorem pearsonCorr_comm {m : ℕ} (x y : TimeSeries m) : pearsonCorr x y = pearsonCorr y x := by
  rw [pearsonCorr_eq_inner_zNormalize_div, pearsonCorr_eq_inner_zNormalize_div, real_inner_comm]

/-- `pearsonCorr x x = 1` for any non-constant time series `x`. -/
theorem pearsonCorr_self {m : ℕ} {x : TimeSeries m} (hx : 0 < seriesStd x) :
    pearsonCorr x x = 1 := by
  have hm : 0 < m := pos_of_seriesStd_pos hx
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [pearsonCorr_eq_inner_zNormalize_div, real_inner_self_eq_norm_sq, norm_zNormalize_sq hx,
    div_self hmR]

/-- Cauchy-Schwarz bound: `|pearsonCorr x y| ≤ 1` for any non-constant time series `x, y`. -/
theorem pearsonCorr_abs_le_one {m : ℕ} {x y : TimeSeries m}
    (hx : 0 < seriesStd x) (hy : 0 < seriesStd y) :
    |pearsonCorr x y| ≤ 1 := by
  have hm : 0 < m := pos_of_seriesStd_pos hx
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [pearsonCorr_eq_inner_zNormalize_div, abs_div, abs_of_pos hmPos, div_le_one hmPos]
  calc
    |inner ℝ (zNormalize x) (zNormalize y)| ≤ ‖zNormalize x‖ * ‖zNormalize y‖ :=
      abs_real_inner_le_norm _ _
    _ = Real.sqrt m * Real.sqrt m := by rw [norm_zNormalize hx, norm_zNormalize hy]
    _ = m := Real.mul_self_sqrt hmPos.le

/-- Squared `$z$-normalized Euclidean distance` expressed via Pearson correlation:
`d_z(x, y)^2 = 2 m (1 - ρ(x, y))`. -/
theorem zNormDist_sq_eq_pearsonCorr {m : ℕ} {x y : TimeSeries m}
    (hx : 0 < seriesStd x) (hy : 0 < seriesStd y) :
    zNormDist x y ^ 2 = 2 * (m : ℝ) * (1 - pearsonCorr x y) := by
  have hm : 0 < m := pos_of_seriesStd_pos hx
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [zNormDist, dist_eq_norm, norm_sub_sq_real, norm_zNormalize_sq hx, norm_zNormalize_sq hy,
    pearsonCorr_eq_inner_zNormalize_div]
  field_simp [hmR]
  ring

/-- Exact Mueen-Keogh identity relating `$z$-normalized Euclidean distance` and Pearson
correlation: `d_z(x, y) = √(2 m (1 - ρ(x, y)))` (`main.tex:177-178`). -/
theorem zNormDist_eq_sqrt_pearsonCorr {m : ℕ} {x y : TimeSeries m}
    (hx : 0 < seriesStd x) (hy : 0 < seriesStd y) :
    zNormDist x y = Real.sqrt (2 * (m : ℝ) * (1 - pearsonCorr x y)) := by
  rw [← zNormDist_sq_eq_pearsonCorr hx hy, Real.sqrt_sq (zNormDist_nonneg x y)]

/-- Upper bound `zNormDist x y ≤ 2 √m` for non-constant subsequences. -/
theorem zNormDist_le_two_sqrt {m : ℕ} {x y : TimeSeries m}
    (hx : 0 < seriesStd x) (hy : 0 < seriesStd y) :
    zNormDist x y ≤ 2 * Real.sqrt m := by
  have hcorr : -1 ≤ pearsonCorr x y := (abs_le.1 (pearsonCorr_abs_le_one hx hy)).1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [zNormDist_eq_sqrt_pearsonCorr hx hy]
  calc
    Real.sqrt (2 * (m : ℝ) * (1 - pearsonCorr x y))
      ≤ Real.sqrt (4 * (m : ℝ)) := by
          apply Real.sqrt_le_sqrt
          nlinarith
    _ = 2 * Real.sqrt m := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Order-reversing equivalence between Pearson correlation and `$z$-normalized` Euclidean
distance: maximizing Pearson correlation is equivalent to minimizing `zNormDist`. -/
theorem pearsonCorr_le_iff_zNormDist_ge {m : ℕ} {x y z : TimeSeries m}
    (hx : 0 < seriesStd x) (hy : 0 < seriesStd y) (hz : 0 < seriesStd z) :
    pearsonCorr x y ≤ pearsonCorr x z ↔ zNormDist x z ≤ zNormDist x y := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.2 (pos_of_seriesStd_pos hx)
  have hsq : zNormDist x z ≤ zNormDist x y ↔ zNormDist x z ^ 2 ≤ zNormDist x y ^ 2 := by
    constructor
    · intro h; nlinarith [zNormDist_nonneg x z, zNormDist_nonneg x y]
    · intro h
      have := Real.sqrt_le_sqrt h
      simpa only [Real.sqrt_sq (zNormDist_nonneg x z), Real.sqrt_sq (zNormDist_nonneg x y)]
        using this
  rw [hsq, zNormDist_sq_eq_pearsonCorr hx hz, zNormDist_sq_eq_pearsonCorr hx hy]
  constructor <;> intro h <;> nlinarith

end Papers.arxiv_2112_12965
