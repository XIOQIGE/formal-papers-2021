module

public import Papers.arxiv_2112_13932.Concentration
public import Papers.arxiv_2112_13932.NoiseWitnesses
public import Papers.arxiv_2112_13932.Reformulation
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.Algebra.Order.Chebyshev

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Summers, Maryam Kamgarpour,
   "Distributionally Robust Bootstrap Optimization", arXiv:2112.13932,
   https://arxiv.org/abs/2112.13932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Matrix Spectral Bounds, Wasserstein Lower Bounds, and Joint Non-Vacuity

Establishes explicit design-matrix bounds (`onesColMatrix`, `firstUnitColMatrix`), Wasserstein
lower bounds via Kantorovich–Rubinstein and Dirac distance identities, and joint non-vacuity
witnesses for the distributionally robust bootstrap optimization framework.

## Main results

- `onesColMatrix`, `isUnit_det_gramMatrix_onesColMatrix`, `olsSpectralNorm_onesColMatrix_le`,
  `residualSqrtSpectralNorm_onesColMatrix_le`, `firstUnitColMatrix`: explicit full-rank design
  matrices and exact/tight spectral norm bounds.
- `le_wassersteinDist_one_finOne`, `le_wassersteinDist_one_real`, `wassersteinDist_two_dirac_sq`,
  `wassersteinDist_two_dirac_one_zero`: Wasserstein lower bounds via
  Kantorovich–Rubinstein and Dirac distance formulas.
- `nonvacuity_bootstrap_regression`, `outOfSample_safety_guarantee_nonvacuous`: joint non-vacuity
  witnesses inhabiting all regression, bootstrap, ambiguity-set, and safety-guarantee hypotheses.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_13932

open MeasureTheory ProbabilityTheory Matrix ChanceConstrained Filter
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### Explicit Design Matrices and Spectral Norm Bounds -/

/-- All-ones single-column design matrix $\mathbf{1}_n \in \mathbb{R}^{n \times 1}$. -/
def onesColMatrix (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

lemma onesColMatrix_def (n : ℕ) : onesColMatrix n = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp]
lemma onesColMatrix_apply (n : ℕ) (i : Fin n) (j : Fin 1) : onesColMatrix n i j = 1 := by rfl

theorem gramMatrix_onesColMatrix (n : ℕ) :
    gramMatrix (onesColMatrix n) = Matrix.of fun _ _ ↦ (n : ℝ) := by
  rw [gramMatrix_def]
  ext i j
  simp [Matrix.mul_apply, onesColMatrix_def]

theorem isUnit_det_gramMatrix_onesColMatrix {n : ℕ} (hn : 0 < n) :
    IsUnit (gramMatrix (onesColMatrix n)).det := by
  rw [gramMatrix_onesColMatrix, Matrix.det_fin_one]
  exact Ne.isUnit (Nat.cast_ne_zero.mpr hn.ne')

theorem olsMatrix_onesColMatrix {n : ℕ} (hn : 0 < n) :
    olsMatrix (onesColMatrix n) = Matrix.of fun _ _ ↦ (n : ℝ)⁻¹ := by
  have hinv : (gramMatrix (onesColMatrix n))⁻¹ = Matrix.of fun _ _ ↦ (n : ℝ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [gramMatrix_onesColMatrix, Matrix.mul_apply, hn0]
  ext j i
  rw [olsMatrix_def, hinv]
  simp [Matrix.mul_apply, onesColMatrix_def]

theorem projMatrix_onesColMatrix {n : ℕ} (hn : 0 < n) :
    projMatrix (onesColMatrix n) = (n : ℝ)⁻¹ • onesMatrix n := by
  have hinv : (gramMatrix (onesColMatrix n))⁻¹ = Matrix.of fun _ _ ↦ (n : ℝ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [gramMatrix_onesColMatrix, Matrix.mul_apply, hn0]
  ext i j
  rw [projMatrix_def, hinv]
  simp [Matrix.mul_apply, onesColMatrix_def, onesMatrix_def]

theorem olsSpectralNorm_onesColMatrix_le {n : ℕ} (hn : 0 < n) :
    0 < olsSpectralNorm (onesColMatrix n) ∧
      olsSpectralNorm (onesColMatrix n) ≤ (Real.sqrt n)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnorm_pos : 0 < olsSpectralNorm (onesColMatrix n) := by
    rw [olsSpectralNorm_def]
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
    have hv_img : (olsMatrix (onesColMatrix n)).toEuclideanLin v =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext j
      simp [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        olsMatrix_onesColMatrix hn, hn_pos.ne']
    have hv_norm : ‖(olsMatrix (onesColMatrix n)).toEuclideanLin v‖ = 1 := by
      rw [hv_img, EuclideanSpace.norm_eq]
      simp
    have hle := (olsMatrix (onesColMatrix n)).l2_opNorm_mulVec v
    change ‖(olsMatrix (onesColMatrix n)).toEuclideanLin v‖ ≤
      ‖olsMatrix (onesColMatrix n)‖ * ‖v‖ at hle
    rw [hv_norm] at hle
    by_contra hnot
    have h0 : ‖olsMatrix (onesColMatrix n)‖ = 0 :=
      le_antisymm (not_lt.mp hnot) (norm_nonneg _)
    rw [h0, zero_mul] at hle
    linarith
  have hnorm_le : olsSpectralNorm (onesColMatrix n) ≤ (Real.sqrt n)⁻¹ := by
    rw [olsSpectralNorm_def, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    change ‖(olsMatrix (onesColMatrix n)).toEuclideanLin v‖ ≤ (Real.sqrt n)⁻¹ * ‖v‖
    have hsq_sum : (∑ i : Fin n, v.ofLp i) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ v.ofLp i)
    have hnorm_sq : ‖(olsMatrix (onesColMatrix n)).toEuclideanLin v‖ ^ 2 ≤
        ((Real.sqrt n)⁻¹ * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        olsMatrix_onesColMatrix hn, Matrix.of_apply, ← Finset.mul_sum]
      calc ((n : ℝ)⁻¹ * ∑ i : Fin n, v.ofLp i) ^ 2
          = (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, v.ofLp i) ^ 2 := by ring
        _ ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hsq_sum (by positivity)
        _ = ((Real.sqrt n)⁻¹ * ‖v‖) ^ 2 := by
          simp only [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hn_pos.ne']
    exact (Real.le_sqrt_of_sq_le hnorm_sq).trans_eq (Real.sqrt_sq (by positivity))
  exact ⟨hnorm_pos, hnorm_le⟩

theorem residualSqrtSpectralNorm_onesColMatrix_le {n : ℕ} (hn : 0 < n) :
    0 < residualSqrtSpectralNorm (onesColMatrix n) ∧
      residualSqrtSpectralNorm (onesColMatrix n) ≤ Real.sqrt (2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hX := isUnit_det_gramMatrix_onesColMatrix hn
  have hS_sq : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖(residualDiscrepancySqrt (onesColMatrix n)).toEuclideanLin v‖ ^ 2 =
        2 * (n : ℝ)⁻¹ * (∑ i : Fin n, v.ofLp i) ^ 2 := fun v ↦ by
    have hq := inv_mul_norm_residualDiscrepancySqrt_sq hn hX v
    have hproj : ‖(projMatrix (onesColMatrix n)).toEuclideanLin v‖ ^ 2 =
        (n : ℝ) * (vectorMean v) ^ 2 := by
      rw [projMatrix_onesColMatrix hn, EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin n,
          (((n : ℝ)⁻¹ • onesMatrix n).toEuclideanLin v).ofLp i = vectorMean v := fun i ↦ by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          onesMatrix_apply, vectorMean_def]
      simp_rw [hcoord, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hproj, inv_mul_cancel_left₀ hn_pos.ne'] at hq
    have hmean_sq : (n : ℝ) * (2 * (vectorMean v) ^ 2) =
        2 * (n : ℝ)⁻¹ * (∑ i : Fin n, v.ofLp i) ^ 2 := by
      rw [vectorMean_def]
      field_simp [hn_pos.ne']
    calc ‖(residualDiscrepancySqrt (onesColMatrix n)).toEuclideanLin v‖ ^ 2
        = (n : ℝ) * ((n : ℝ)⁻¹ *
            ‖(residualDiscrepancySqrt (onesColMatrix n)).toEuclideanLin v‖ ^ 2) := by
          field_simp [hn_pos.ne']
      _ = (n : ℝ) * ((vectorMean v) ^ 2 + (vectorMean v) ^ 2) := by rw [hq]
      _ = (n : ℝ) * (2 * (vectorMean v) ^ 2) := by ring
      _ = 2 * (n : ℝ)⁻¹ * (∑ i : Fin n, v.ofLp i) ^ 2 := hmean_sq
  have hS_pos : 0 < ‖residualDiscrepancySqrt (onesColMatrix n)‖ := by
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hSv_sq : ‖(residualDiscrepancySqrt (onesColMatrix n)).toEuclideanLin v‖ ^ 2 =
        2 * (n : ℝ) := by
      rw [hS_sq v]
      simp [v, Finset.sum_const, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hle := (residualDiscrepancySqrt (onesColMatrix n)).l2_opNorm_mulVec v
    have hSv_pos : 0 < ‖(residualDiscrepancySqrt (onesColMatrix n)).toEuclideanLin v‖ := by
      by_contra hle0
      have h0 : ‖(residualDiscrepancySqrt (onesColMatrix n)).toEuclideanLin v‖ = 0 :=
        le_antisymm (not_lt.mp hle0) (norm_nonneg _)
      simp [h0] at hSv_sq
      linarith
    by_contra hnot
    have h0 : ‖residualDiscrepancySqrt (onesColMatrix n)‖ = 0 :=
      le_antisymm (not_lt.mp hnot) (norm_nonneg _)
    change ‖(residualDiscrepancySqrt (onesColMatrix n)).toEuclideanLin v‖ ≤
      ‖residualDiscrepancySqrt (onesColMatrix n)‖ * ‖v‖ at hle
    rw [h0, zero_mul] at hle
    linarith
  have hS_le : ‖residualDiscrepancySqrt (onesColMatrix n)‖ ≤ Real.sqrt 2 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun v ↦ ?_
    change ‖(residualDiscrepancySqrt (onesColMatrix n)).toEuclideanLin v‖ ≤ Real.sqrt 2 * ‖v‖
    have hsq_sum : (∑ i : Fin n, v.ofLp i) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i ↦ v.ofLp i)
    have hbound : ‖(residualDiscrepancySqrt (onesColMatrix n)).toEuclideanLin v‖ ^ 2 ≤
        (Real.sqrt 2 * ‖v‖) ^ 2 := by
      rw [hS_sq v, mul_pow, Real.sq_sqrt zero_le_two]
      calc 2 * (n : ℝ)⁻¹ * (∑ i : Fin n, v.ofLp i) ^ 2
          ≤ 2 * (n : ℝ)⁻¹ * ((n : ℝ) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hsq_sum (by positivity)
        _ = 2 * ‖v‖ ^ 2 := by field_simp [hn_pos.ne']
    exact (Real.le_sqrt_of_sq_le hbound).trans_eq (Real.sqrt_sq (by positivity))
  refine ⟨?_, ?_⟩
  · rw [residualSqrtSpectralNorm_def]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos)) hS_pos
  · rw [residualSqrtSpectralNorm_def, Real.sqrt_div zero_le_two, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hS_le (by positivity)

/-- Design matrix $X = [1, 0, 0]^T \in \mathbb{R}^{3 \times 1}$ used in the `thm:wassconc1`
refutation ($n = 3 > p + 1 = 2$). -/
def firstUnitColMatrix : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

lemma firstUnitColMatrix_def :
    firstUnitColMatrix = Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := by rfl

theorem gramMatrix_firstUnitColMatrix : gramMatrix firstUnitColMatrix = 1 := by
  rw [gramMatrix_def]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, firstUnitColMatrix_def]

theorem isUnit_det_gramMatrix_firstUnitColMatrix : IsUnit (gramMatrix firstUnitColMatrix).det := by
  rw [gramMatrix_firstUnitColMatrix, Matrix.det_one]
  exact isUnit_one

theorem olsMatrix_firstUnitColMatrix :
    olsMatrix firstUnitColMatrix = Matrix.of fun _ i ↦ if i = 0 then 1 else 0 := by
  ext j i
  rw [olsMatrix_def, gramMatrix_firstUnitColMatrix, inv_one, Matrix.one_mul]
  simp [firstUnitColMatrix_def]

/-! ### Wasserstein Distance Lower Bounds -/

/-- Kantorovich–Rubinstein mean-difference lower bound on $\mathbb{R}^1$:
$|\mathbf{E}_\mu[x_0] - \mathbf{E}_\nu[x_0]| \le d_1(\mu, \nu)$. -/
theorem le_wassersteinDist_one_finOne
    (μ ν : Measure (EuclideanSpace ℝ (Fin 1)))
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) μ)
    (hν : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) ν)
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    |(∫ x, x.ofLp 0 ∂μ) - (∫ x, x.ofLp 0 ∂ν)| ≤ wassersteinDist 1 μ ν := by
  have hLip1 : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hLip2 : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x.ofLp 0) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm,
        show -x.ofLp 0 - -y.ofLp 0 = y.ofLp 0 - x.ofLp 0 by ring]
      simpa [Real.norm_eq_abs, norm_sub_rev] using PiLp.norm_apply_le (y - x) 0
  have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip1 hμ hν
  have h2 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip2 hμ.neg hν.neg
  simp_rw [integral_neg] at h2
  have hr1 : (∫ x, x.ofLp 0 ∂μ) - (∫ x, x.ofLp 0 ∂ν) ≤ wassersteinDist 1 μ ν := by
    rw [wassersteinDist_def]
    exact ENNReal.ofReal_le_iff_le_toReal hfin |>.mp h1
  have hr2 : (∫ x, x.ofLp 0 ∂ν) - (∫ x, x.ofLp 0 ∂μ) ≤ wassersteinDist 1 μ ν := by
    rw [wassersteinDist_def]
    refine ENNReal.ofReal_le_iff_le_toReal hfin |>.mp ?_
    simpa [sub_eq_add_neg, add_comm] using h2
  exact abs_le.mpr ⟨by linarith, hr1⟩

/-- Kantorovich–Rubinstein mean-difference lower bound on $\mathbb{R}$:
$|\mathbf{E}_\mu[x] - \mathbf{E}_\nu[x]| \le d_1(\mu, \nu)$. -/
theorem le_wassersteinDist_one_real (μ ν : Measure ℝ)
    (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν)
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    |(∫ x, x ∂μ) - (∫ x, x ∂ν)| ≤ wassersteinDist 1 μ ν := by
  have hLip1 : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
  have hLip2 : LipschitzWith 1 (fun x : ℝ ↦ -x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp [NNReal.coe_one, Real.dist_eq]
  have h1 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip1 hμ hν
  have h2 := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hLip2 hμ.neg hν.neg
  rw [integral_neg (fun x : ℝ ↦ x), integral_neg (fun x : ℝ ↦ x)] at h2
  have hr1 : (∫ x, x ∂μ) - (∫ x, x ∂ν) ≤ wassersteinDist 1 μ ν := by
    rw [wassersteinDist_def]
    exact ENNReal.ofReal_le_iff_le_toReal hfin |>.mp h1
  have hr2 : (∫ x, x ∂ν) - (∫ x, x ∂μ) ≤ wassersteinDist 1 μ ν := by
    rw [wassersteinDist_def]
    refine ENNReal.ofReal_le_iff_le_toReal hfin |>.mp ?_
    simpa [sub_eq_add_neg, add_comm] using h2
  exact abs_le.mpr ⟨by linarith, hr1⟩

/-- Exact $2$-Wasserstein distance squared from a measure $\mu$ on $\mathbb{R}$ to a Dirac mass
$\delta_z$: $d_2(\mu, \delta_z)^2 = \int (x - z)^2 \, d\mu(x)$. -/
theorem wassersteinDist_two_dirac_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ1 : Integrable (id : ℝ → ℝ) μ) (hμ2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (z : ℝ) :
    ∫ x : ℝ, (x - z) ^ 2 ∂μ = wassersteinDist 2 μ (Measure.dirac z) ^ 2 := by
  have hint_sub : Integrable (fun x : ℝ ↦ (x - z) ^ 2) μ := by
    have heq : (fun x : ℝ ↦ (x - z) ^ 2) = fun x ↦ x ^ 2 - 2 * z * x + z ^ 2 := by
      funext x; ring
    rw [heq]
    exact (hμ2.sub (hμ1.const_mul (2 * z))).add (integrable_const (z ^ 2))
  have hed : TauCeti.wassersteinEDist 2 μ (Measure.dirac z) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x : ℝ, (x - z) ^ 2 ∂μ) := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist 2 μ z]
    have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have haesm : AEStronglyMeasurable (fun x : ℝ ↦ edist x z) μ :=
      (continuous_edist.comp
        (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top haesm, one_div, ENNReal.toReal_ofNat]
    rw [← ENNReal.rpow_mul, mul_comm, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
    have hpt : ∀ x : ℝ, ‖edist x z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((x - z) ^ 2) := fun x ↦ by
      rw [eNorm_eq_self, edist_dist, Real.dist_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      congr 1
      rw [Real.rpow_two, sq_abs]
    simp_rw [hpt]
    exact (ofReal_integral_eq_lintegral_ofReal hint_sub (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hfin : TauCeti.wassersteinEDist 2 μ (Measure.dirac z) ≠ ⊤ := by
    intro htop
    have hpow_top : TauCeti.wassersteinEDist 2 μ (Measure.dirac z) ^ (2 : ℝ) = ⊤ := by
      rw [htop, ENNReal.top_rpow_of_pos zero_lt_two]
    rw [hed] at hpow_top
    exact ENNReal.ofReal_ne_top hpow_top
  rw [wassersteinDist_def, ← Real.rpow_natCast _ 2,
    show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
    ENNReal.toReal_rpow, hed, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

theorem wassersteinDist_two_dirac_one_zero :
    wassersteinDist 2 (Measure.dirac (1 : ℝ)) (Measure.dirac (0 : ℝ)) = 1 := by
  rw [wassersteinDist_def, TauCeti.wassersteinEDist_dirac_dirac (by norm_num) (1 : ℝ) 0,
    edist_dist, Real.dist_eq, sub_zero, abs_one, ENNReal.ofReal_one, ENNReal.toReal_one]

/-! ### Joint Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for the regression model, Assumption 1, OLS estimation, residual
bootstrap resampling, distributionally robust ambiguity set, and `IsDRRiskOptimal` on
non-degenerate data ($n = 4, p = 1, k = 1, m = 1$). -/
theorem nonvacuity_bootstrap_regression :
    ∃ (n p k m : ℕ) (_ : 0 < n) (hp : 0 < p) (_ : 0 < k) (_ : 0 < m)
      (X : Matrix (Fin n) (Fin p) ℝ) (_ : IsUnit (gramMatrix X).det)
      (β : EuclideanSpace ℝ (Fin p))
      (ε : Fin n → (Fin n → ℝ) → ℝ) (F : Measure ℝ) (σ α K : ℝ)
      (_ : AlphaSubExpNoiseAssumption (rademacherProdMeasure n 1) n ε F σ α K)
      (ω₀ : Fin n → ℝ) (bIdx : Fin k → Fin n → Fin n)
      (xStar : EuclideanSpace ℝ (Fin p)),
      let y := linearRegressionData X β (WithLp.toLp 2 fun i ↦ ε i ω₀)
      let βHat := olsEstimator X y
      let cRes := (centeredEstimatedResiduals X y).ofLp
      let βStar : Fin k → EuclideanSpace ℝ (Fin p) := fun j ↦
        bootstrapParamEstimate X βHat (WithLp.toLp 2 fun i ↦ cRes (bIdx j i))
      xStar ≠ 0 ∧
      (bootstrapAmbiguitySet 1 βStar (1 / 2)).Nonempty ∧
      IsDRRiskOptimal (m := m) (fun x : EuclideanSpace ℝ (Fin p) ↦ -(x.ofLp ⟨0, hp⟩))
        (fun Q g ↦ ∫ z, g z ∂Q)
        (bootstrapAmbiguitySet 1 βStar (1 / 2))
        (fun (_ : Fin m) β' ↦ β') (fun _ _ ↦ 1) (fun _ ↦ 0) xStar := by
  have hA4 : AlphaSubExpNoiseAssumption (rademacherProdMeasure 4 1) 4
      (fun i ω ↦ ω i) (rademacherScaledMeasure 1) 1 4 2 := by
    simpa only [mul_one] using alphaSubExpNoiseAssumption_rademacher 4 zero_lt_one (by norm_num)
  let ω₀ : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 1 else -1
  let bIdx : Fin 1 → Fin 4 → Fin 4 := fun _ i ↦ i
  let β0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let X0 : Matrix (Fin 4) (Fin 1) ℝ := onesColMatrix 4
  let y0 := linearRegressionData X0 β0 (WithLp.toLp 2 fun i ↦ ω₀ i)
  let βHat0 := olsEstimator X0 y0
  let cRes0 := (centeredEstimatedResiduals X0 y0).ofLp
  let βStar0 : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun j ↦
    bootstrapParamEstimate X0 βHat0 (WithLp.toLp 2 fun i ↦ cRes0 (bIdx j i))
  let xStar0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2 / 3]
  have hβHat_eq : βHat0 = β0 := by
    dsimp only [βHat0, y0]
    rw [olsEstimator_linearRegressionData (isUnit_det_gramMatrix_onesColMatrix (by norm_num))]
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, olsMatrix_onesColMatrix (by norm_num : 0 < 4),
      Matrix.of_apply, Fin.sum_univ_four]
    norm_num [ω₀]
  have hβStar_eq : βStar0 = fun _ : Fin 1 ↦ WithLp.toLp 2 ![1] := by
    ext j r
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    have heHat : estimatedResiduals X0 y0 = WithLp.toLp 2 ω₀ := by
      ext i
      rw [estimatedResiduals_apply]
      dsimp only [y0]
      rw [linearRegressionData_apply]
      have hXβ : X0 *ᵥ (olsEstimator X0 y0).ofLp = X0 *ᵥ β0.ofLp := by
        change X0 *ᵥ βHat0.ofLp = X0 *ᵥ β0.ofLp
        rw [hβHat_eq]
      rw [hXβ]
      ring
    have hcRes_sum : ∑ i : Fin 4, (estimatedResiduals X0 y0).ofLp i = 0 := by
      rw [heHat, Fin.sum_univ_four]
      norm_num [ω₀]
    have hmean0 : vectorMean (estimatedResiduals X0 y0) = 0 := by
      rw [vectorMean_def, hcRes_sum, mul_zero]
    have hcRes_eq : ∀ i : Fin 4, cRes0 i = ω₀ i := fun i ↦ by
      dsimp only [cRes0]
      rw [centeredEstimatedResiduals_def, centerVector_apply, hmean0, sub_zero, heHat]
    dsimp only [βStar0]
    rw [bootstrapParamEstimate_def, bootstrapData_def,
      olsEstimator_linearRegressionData (isUnit_det_gramMatrix_onesColMatrix (by norm_num)),
      hβHat_eq]
    simp only [bIdx, hcRes_eq, WithLp.ofLp_add, Pi.add_apply, β0, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      olsMatrix_onesColMatrix (by norm_num : 0 < 4), Matrix.of_apply, Fin.sum_univ_four]
    norm_num [ω₀]
  refine ⟨4, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, X0,
    isUnit_det_gramMatrix_onesColMatrix (by norm_num), β0, fun i ω ↦ ω i,
    rademacherScaledMeasure 1, 1, 4, 2, hA4, ω₀, bIdx, xStar0, ?_, ?_, ?_⟩
  · intro h0
    have h0' := congr_arg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) h0
    norm_num [xStar0] at h0'
  · dsimp only
    change (bootstrapAmbiguitySet 1 βStar0 (1 / 2)).Nonempty
    refine ⟨empiricalBootstrapParamDist βStar0, ?_⟩
    rw [mem_bootstrapAmbiguitySet_iff, empiricalBootstrapParamDist_def]
    refine ⟨inferInstance, ?_⟩
    rw [TauCeti.wassersteinEDist_self]
    simp
  · dsimp only
    change IsDRRiskOptimal (m := 1) (fun x : EuclideanSpace ℝ (Fin 1) ↦ -(x.ofLp 0))
      (fun Q g ↦ ∫ z, g z ∂Q) (bootstrapAmbiguitySet 1 βStar0 (1 / 2))
      (fun _ β' ↦ β') (fun _ _ ↦ 1) (fun _ ↦ 0) xStar0
    have hebd : empiricalBootstrapParamDist βStar0 = Measure.dirac β0 := by
      ext s hs
      rw [empiricalBootstrapParamDist_def, TauCeti.Probability.empiricalFiniteMeasure_apply hs,
        Measure.dirac_apply' _ hs, hβStar_eq]
      simp [β0]
    rw [isDRRiskOptimal_def]
    refine ⟨?_, ?_⟩
    · rw [isDRRiskFeasible_iff]
      intro _j Q hQ
      rw [mem_bootstrapAmbiguitySet_iff, hebd] at hQ
      rcases hQ with ⟨hQprob, hWle⟩
      have hfinQ : TauCeti.wassersteinEDist 1 Q (Measure.dirac β0) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hWle
      have hW_real : wassersteinDist 1 Q (Measure.dirac β0) ≤ 1 / 2 := by
        rw [wassersteinDist_def]
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hWle
      have hQ_mom : TauCeti.HasFiniteMoment 1 Q := by
        rw [TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
          measurable_edist (μ₀ := Measure.dirac β0)
          (TauCeti.hasFiniteMoment_dirac 1 _)]
        rwa [TauCeti.wassersteinEDist_comm measurable_edist]
      have hLip_id : LipschitzWith 1 (fun β : EuclideanSpace ℝ (Fin 1) ↦ β.ofLp 0) :=
        LipschitzWith.of_dist_le_mul fun u v ↦ by
          rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
      have hInt_Q : Integrable (fun β : EuclideanSpace ℝ (Fin 1) ↦ β.ofLp 0) Q :=
        hQ_mom.integrable_of_lipschitzWith hLip_id
      have hInt_emp : Integrable (fun β : EuclideanSpace ℝ (Fin 1) ↦ β.ofLp 0)
          (Measure.dirac β0) :=
        integrable_dirac (by simp)
      have hmean : |(∫ β, β.ofLp 0 ∂Q) -
          (∫ β, β.ofLp 0 ∂(Measure.dirac β0))| ≤
          wassersteinDist 1 Q (Measure.dirac β0) :=
        le_wassersteinDist_one_finOne Q (Measure.dirac β0) hInt_Q hInt_emp hfinQ
      have hemp_int : ∫ β, β.ofLp 0 ∂(Measure.dirac β0) = 1 := by
        rw [integral_dirac]; rfl
      have hQ_le : ∫ β, β.ofLp 0 ∂Q ≤ 3 / 2 := by
        have := (abs_le.mp hmean).2
        linarith
      have hdot : (fun β : EuclideanSpace ℝ (Fin 1) ↦
          affineSafetyViolation (fun β' ↦ β') (fun _ ↦ 1) β xStar0) =
          fun β ↦ (2 / 3 : ℝ) * β.ofLp 0 - 1 := by
        funext β
        simp [xStar0, dotProduct, mul_comm]
      rw [hdot, integral_sub (hInt_Q.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith
    · intro x hx
      rw [isDRRiskFeasible_iff] at hx
      let Q₀ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac (WithLp.toLp 2 ![3 / 2])
      have hQ₀_mem : Q₀ ∈ bootstrapAmbiguitySet 1 βStar0 (1 / 2) := by
        rw [mem_bootstrapAmbiguitySet_iff, hebd]
        refine ⟨inferInstance, ?_⟩
        rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, dist_eq_norm,
          EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_one, Fin.isValue, WithLp.ofLp_sub, Pi.sub_apply,
          Real.norm_eq_abs, sq_abs]
        rw [Real.sqrt_sq_eq_abs]
        have hval : |(WithLp.toLp 2 ![3 / 2] : EuclideanSpace ℝ (Fin 1)).ofLp 0 -
            β0.ofLp 0| = 1 / 2 := by
          norm_num [β0]
        rw [hval]
      have hx0 := hx 0 Q₀ hQ₀_mem
      have hdot : ∫ z, affineSafetyViolation (fun β' ↦ β') (fun _ ↦ 1) z x ∂Q₀ =
          (3 / 2 : ℝ) * x.ofLp 0 - 1 := by
        rw [integral_dirac]
        simp [dotProduct]
      rw [hdot] at hx0
      change -(xStar0.ofLp 0) ≤ -(x.ofLp 0)
      have hxstar0 : xStar0.ofLp 0 = 2 / 3 := rfl
      linarith

/-- Non-vacuity witness for `outOfSample_safety_guarantee_of_concentration` showing that the
concentration hypothesis, DR feasibility, and out-of-sample safety conclusion hold jointly and
non-trivially (with $\delta = 0, \epsilon = 3$) for bounded Rademacher residuals ($n = 4, p = 1$).
-/
theorem outOfSample_safety_guarantee_nonvacuous :
    let P : Measure (Fin 4 → ℝ) := rademacherProdMeasure 4 1
    let X : Matrix (Fin 4) (Fin 1) ℝ := onesColMatrix 4
    let β : EuclideanSpace ℝ (Fin 1) := 0
    let F : Measure ℝ := rademacherScaledMeasure 1
    let PhiF : Measure (EuclideanSpace ℝ (Fin 1)) := paramDist X β F
    let βStar : (Fin 4 → ℝ) → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ b ↦ b
    let b : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let xStar : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    AlphaSubExpNoiseAssumption P 4 (fun i ω ↦ ω i) F 1 4 2 ∧
    P.real {ω | (3 : ℝ) ≤ wassersteinDist 1 PhiF (empiricalBootstrapParamDist (βStar ω))} ≤ 0 ∧
    (∀ ω, IsDRRiskFeasible (fun Q g ↦ ∫ z, g z ∂Q)
      (bootstrapAmbiguitySet 1 (βStar ω) 3) a b (fun _ ↦ 0) (xStar ω)) ∧
    1 - (0 : ℝ) ≤ P.real {ω |
      (∫ z, affineSafetyViolation (a 0) (b 0) z (xStar ω) ∂PhiF) ≤ 0} := by
  dsimp only
  let P : Measure (Fin 4 → ℝ) := rademacherProdMeasure 4 1
  let X : Matrix (Fin 4) (Fin 1) ℝ := onesColMatrix 4
  let β : EuclideanSpace ℝ (Fin 1) := 0
  let F : Measure ℝ := rademacherScaledMeasure 1
  let PhiF : Measure (EuclideanSpace ℝ (Fin 1)) := paramDist X β F
  let βStar : (Fin 4 → ℝ) → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let a : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ b ↦ b
  let b : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
  let xStar : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hA4 : AlphaSubExpNoiseAssumption P 4 (fun i ω ↦ ω i) F 1 4 2 := by
    simpa only [mul_one] using alphaSubExpNoiseAssumption_rademacher 4 zero_lt_one (by norm_num)
  have hPhi_prob : IsProbabilityMeasure PhiF := by
    rw [show PhiF = paramDist X β F by rfl, paramDist_def]
    have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin 4) ↦
        β + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hebd : ∀ ω, empiricalBootstrapParamDist (βStar ω) =
      Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) := fun _ ↦ by
    ext s hs
    rw [empiricalBootstrapParamDist_def, TauCeti.Probability.empiricalFiniteMeasure_apply hs,
      Measure.dirac_apply' _ hs]
    simp [βStar]
  have hsupp_F : ∀ᵐ x ∂F, |x| ≤ 1 := by
    rw [ae_iff, show F = rademacherScaledMeasure 1 by rfl, rademacherScaledMeasure_def]
    simp only [one_mul]
    rw [Measure.map_id']
    have hc : TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1}ᶜ) = 0 := by
      rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
      simp
    refine measure_mono_null (t := {(-1 : ℝ), 1}ᶜ) (fun x hx ↦ ?_) hc
    intro hx2
    rcases hx2 with rfl | rfl <;> simp at hx
  have hpi_ae : ∀ᵐ v ∂(Measure.pi fun _ : Fin 4 ↦ F), ∀ i : Fin 4, |v i| ≤ 1 := by
    rw [Filter.eventually_all]
    exact fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ F)
      i).quasiMeasurePreserving.ae hsupp_F
  have hiid_ae : ∀ᵐ ε ∂(iidResidualVecDist 4 F), ‖ε‖ ≤ 2 := by
    rw [iidResidualVecDist_def, ae_map_iff (WithLp.measurable_toLp 2 _).aemeasurable
      (measurableSet_le measurable_norm measurable_const)]
    refine hpi_ae.mono fun v hv ↦ ?_
    have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 4, ‖v i‖ ^ 2
          ≤ ∑ _i : Fin 4, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by simpa using hv i)
        _ = 4 := by simp
        _ = 2 ^ 2 := by norm_num
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq zero_le_two)
  have hPhi_ae : ∀ᵐ z ∂PhiF, ‖z‖ ≤ 1 := by
    have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin 4) ↦
        β + (olsMatrix X).toEuclideanLin ε) :=
      continuous_const.add (olsMatrix X).toEuclideanLin.continuous_of_finiteDimensional
    rw [show PhiF = paramDist X β F by rfl, paramDist_def,
      ae_map_iff hcont.aemeasurable (measurableSet_le measurable_norm measurable_const)]
    refine hiid_ae.mono fun ε hε ↦ ?_
    have hnorm : ‖(olsMatrix X).toEuclideanLin ε‖ ≤ ‖olsMatrix X‖ * ‖ε‖ :=
      (olsMatrix X).l2_opNorm_mulVec ε
    have hols : olsSpectralNorm X ≤ (Real.sqrt 4)⁻¹ :=
      (olsSpectralNorm_onesColMatrix_le (by norm_num)).2
    rw [olsSpectralNorm_def] at hols
    have hsqrt4 : (Real.sqrt 4)⁻¹ = (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      norm_num
    rw [hsqrt4] at hols
    calc ‖β + (olsMatrix X).toEuclideanLin ε‖
        = ‖(olsMatrix X).toEuclideanLin ε‖ := by simp [β]
      _ ≤ ‖olsMatrix X‖ * ‖ε‖ := hnorm
      _ ≤ (1 / 2 : ℝ) * 2 := mul_le_mul hols hε (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have haesm_ed : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 1) ↦ edist z 0) PhiF :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
  have hW_le : ∀ ω, wassersteinDist 1 PhiF (empiricalBootstrapParamDist (βStar ω)) ≤ 1 :=
    fun ω ↦ by
      rw [hebd ω, wassersteinDist_def, TauCeti.wassersteinEDist_dirac_right measurable_edist]
      have hle : eLpNorm (fun z : EuclideanSpace ℝ (Fin 1) ↦ edist z 0) 1 PhiF ≤ 1 := by
        rw [eLpNorm_one_eq_lintegral_eNorm haesm_ed]
        calc ∫⁻ z, ‖edist z 0‖ₑ ∂PhiF
            ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂PhiF := lintegral_mono_ae (hPhi_ae.mono fun z hz ↦ by
              rw [eNorm_eq_self, edist_dist, dist_zero_right]
              exact ENNReal.ofReal_le_one.mpr hz)
          _ = 1 := by simp
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hfin : ∀ ω, TauCeti.wassersteinEDist 1 PhiF (empiricalBootstrapParamDist (βStar ω)) ≠ ⊤ :=
    fun ω ↦ by
      rw [hebd ω, TauCeti.wassersteinEDist_dirac_right measurable_edist,
        eLpNorm_one_eq_lintegral_eNorm haesm_ed]
      have hle : ∫⁻ z, ‖edist z 0‖ₑ ∂PhiF ≤ 1 := by
        calc ∫⁻ z, ‖edist z 0‖ₑ ∂PhiF
            ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂PhiF := lintegral_mono_ae (hPhi_ae.mono fun z hz ↦ by
              rw [eNorm_eq_self, edist_dist, dist_zero_right]
              exact ENNReal.ofReal_le_one.mpr hz)
          _ = 1 := by simp
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hBad_empty : {ω : Fin 4 → ℝ |
      (3 : ℝ) ≤ wassersteinDist 1 PhiF (empiricalBootstrapParamDist (βStar ω))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_le]
    exact (hW_le ω).trans_lt (by norm_num)
  have hconc : P.real {ω |
      (3 : ℝ) ≤ wassersteinDist 1 PhiF (empiricalBootstrapParamDist (βStar ω))} ≤ 0 := by
    rw [hBad_empty, measureReal_empty]
  have hmeas_bad : NullMeasurableSet {ω : Fin 4 → ℝ |
      (3 : ℝ) ≤ wassersteinDist 1 PhiF (empiricalBootstrapParamDist (βStar ω))} P := by
    rw [hBad_empty]; exact nullMeasurableSet_empty
  have hfeas : ∀ ω, IsDRRiskFeasible (fun Q g ↦ ∫ z, g z ∂Q)
      (bootstrapAmbiguitySet 1 (βStar ω) 3) a b (fun _ ↦ 0) (xStar ω) := fun ω ↦ by
    rw [isDRRiskFeasible_iff]
    intro j Q hQ
    have hpt : (fun β : EuclideanSpace ℝ (Fin 1) ↦
        affineSafetyViolation (a 0) (b 0) β (xStar ω)) = fun _ ↦ (-1 : ℝ) := by
      funext z; simp [a, b, xStar]
    rw [mem_bootstrapAmbiguitySet_iff] at hQ
    rcases hQ with ⟨hQp, _⟩
    have hj : j = 0 := Subsingleton.elim j 0
    rw [hj, hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  exact ⟨hA4, hconc, hfeas, outOfSample_safety_guarantee_of_concentration P 1
    (fun Q g ↦ ∫ z, g z ∂Q) a b (fun _ ↦ 0) PhiF βStar hconc hfin xStar hfeas 0 hmeas_bad⟩

end Papers.arxiv_2112_13932
