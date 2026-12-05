module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2102_12016.DFBGNInterpolation

import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.Matrix
import TauCeti.Probability.Distributions.MatrixNormal.Rank

/-!
# DFBGN Interpolation Set Management, Drop Rules, and Algorithm 5 (`arXiv:2102.12016`, Sec. 4.2–4.4)

Formalization of Sections 4.2–4.4 (`sec_dfbgn_full_algo`, `sec_dfbgn_interp_set`,
`sec_scalability_practicality`, lines 1176–1420) of Coralia Cartis and Lindon Roberts, *Scalable
Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization*
(`dfbgn.tex`, `arXiv:2102.12016`), built on `Mathlib`, `TauCeti`,
and `PaperLib` carriers in `namespace Papers.arxiv_2102_12016`.

## Main declarations

- **Drop scores and subspace Lagrange polynomials**:
  - `Papers.arxiv_2102_12016.dfbgnDropScore`,
    `Papers.arxiv_2102_12016.dfbgnDropScore_nonneg`,
    `Papers.arxiv_2102_12016.dfbgnDropScore_mono_dist`,
    `Papers.arxiv_2102_12016.sSup_abs_affine_closedBall`,
    `Papers.arxiv_2102_12016.dfbgnDropScore_affine_eq`,
    `Papers.arxiv_2102_12016.dfbgnDropScore_affine_apply_eq`,
    `Papers.arxiv_2102_12016.norm_toLp_mulVec_of_isUnitaryCols`,
    `Papers.arxiv_2102_12016.dfbgnDropScore_subspaceLagrange_eq`,
    `Papers.arxiv_2102_12016.subspaceLagrange_interp`.
- **Adaptive `p` stopping and drop counts**:
  - `Papers.arxiv_2102_12016.IsAdaptiveStop`,
    `Papers.arxiv_2102_12016.isAdaptiveStop_iff_opNorm`,
    `Papers.arxiv_2102_12016.dfbgnAdaptiveAlpha`,
    `Papers.arxiv_2102_12016.dfbgnAdaptiveAlpha_nonneg`,
    `Papers.arxiv_2102_12016.dfbgnAdaptiveAlpha_pos`,
    `Papers.arxiv_2102_12016.dfbgnAdaptiveAlpha_le`,
    `Papers.arxiv_2102_12016.isAdaptiveStop_of_full_dim`,
    `Papers.arxiv_2102_12016.dfbgnDropCount`,
    `Papers.arxiv_2102_12016.dfbgnDropCount_le`,
    `Papers.arxiv_2102_12016.one_le_dfbgnDropCount`,
    `Papers.arxiv_2102_12016.two_le_dfbgnDropCount_true`,
    `Papers.arxiv_2102_12016.dfbgnDefaultDrop`,
    `Papers.arxiv_2102_12016.dfbgnDefaultDrop_le`,
    `Papers.arxiv_2102_12016.dfbgnDropCount_defaultDrop_true`,
    `Papers.arxiv_2102_12016.dfbgnDropCount_defaultDrop_false`.
- **Orthogonal direction generation (Algorithm 5)**:
  - `Papers.arxiv_2102_12016.projCompl`,
    `Papers.arxiv_2102_12016.transpose_mul_projCompl_eq_zero`,
    `Papers.arxiv_2102_12016.dotProduct_projCompl_col_eq_zero`,
    `Papers.arxiv_2102_12016.isIdempotent_one_sub_mul_transpose`,
    `Papers.arxiv_2102_12016.posSemidef_one_sub_mul_transpose`,
    `Papers.arxiv_2102_12016.rank_one_sub_mul_transpose`,
    `Papers.arxiv_2102_12016.ae_rank_projCompl_eq`,
    `Papers.arxiv_2102_12016.ae_rank_stdGaussianMatrix_eq`,
    `Papers.arxiv_2102_12016.concatColsFin`,
    `Papers.arxiv_2102_12016.isUnitaryCols_fromCols`,
    `Papers.arxiv_2102_12016.isUnitaryCols_concatColsFin`,
    `Papers.arxiv_2102_12016.exists_orthogonal_thin_qr_of_projCompl`,
    `Papers.arxiv_2102_12016.ae_exists_orthogonal_thin_qr_projCompl`.
- **Non-vacuity witnesses**:
  - `Papers.arxiv_2102_12016.dfbgnDropScore_fin2_witness`,
    `Papers.arxiv_2102_12016.adaptiveStop_dropCount_witness`,
    `Papers.arxiv_2102_12016.projCompl_fin3_witness`.

## Source correspondence

- Section 4.2 (``), ``:
  - Lines 1199, 1202: `dfbgnDropCount`.
  - Adaptive `p` stopping (`\eqref{eq_adaptive_p}`, line 1295): `IsAdaptiveStop`,
    `dfbgnAdaptiveAlpha`.
- Section 4.3 (``), ``,
  ``:
  - `\eqref{eq_drop_thresh}` (line 1322): `dfbgnDropScore`, `dfbgnDropScore_affine_eq`,
    `dfbgnDropScore_subspaceLagrange_eq`, `subspaceLagrange_interp`.
  - `\eqref{eq_orthogonality}` (line 1383): `projCompl`, `transpose_mul_projCompl_eq_zero`,
    `dotProduct_projCompl_col_eq_zero`, `concatColsFin`, `isUnitaryCols_fromCols`,
    `isUnitaryCols_concatColsFin`, `exists_orthogonal_thin_qr_of_projCompl`.
  - `` (lines 1390–1401): `posSemidef_one_sub_mul_transpose`,
    `rank_one_sub_mul_transpose`, `ae_rank_projCompl_eq`, `ae_rank_stdGaussianMatrix_eq`,
    `ae_exists_orthogonal_thin_qr_projCompl`.
- Section 4.4 (``): `dfbgnDefaultDrop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12016

open MeasureTheory
open scoped InnerProductSpace Matrix

/-! ### 1. DFBGN drop scores, adaptive `p` stopping, and Algorithm 5 -/

section DropScore

/-- Point-removal geometry score `θ_t` from Algorithm 4 (`\eqref{eq_drop_thresh}`):
`sup_{x ∈ B(xNext, ΔNext)} |ℓ x| * max (‖y - xNext‖ ^ 4 / ΔNext ^ 4) 1`. -/
noncomputable def dfbgnDropScore {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y xNext : EuclideanSpace ℝ (Fin n)) (ΔNext : ℝ) : ℝ :=
  sSup ((fun x ↦ |ℓ x|) '' Metric.closedBall xNext ΔNext) *
    max (‖y - xNext‖ ^ 4 / ΔNext ^ 4) 1

theorem dfbgnDropScore_def {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y xNext : EuclideanSpace ℝ (Fin n)) (ΔNext : ℝ) :
    dfbgnDropScore ℓ y xNext ΔNext =
      sSup ((fun x ↦ |ℓ x|) '' Metric.closedBall xNext ΔNext) *
        max (‖y - xNext‖ ^ 4 / ΔNext ^ 4) 1 := rfl

/-- Nonnegativity of `dfbgnDropScore` when `0 < ΔNext`. -/
theorem dfbgnDropScore_nonneg {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y xNext : EuclideanSpace ℝ (Fin n)) (ΔNext : ℝ) (hΔ : 0 < ΔNext) :
    0 ≤ dfbgnDropScore ℓ y xNext ΔNext := by
  rw [dfbgnDropScore_def]
  exact mul_nonneg (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _)
    (le_trans (div_nonneg (pow_nonneg (norm_nonneg _) 4) (pow_pos hΔ 4).le) (le_max_left _ _))

/-- Monotonicity of `dfbgnDropScore` with respect to distance `‖y - xNext‖` when `0 < ΔNext`. -/
theorem dfbgnDropScore_mono_dist {n : ℕ} (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    {y₁ y₂ xNext : EuclideanSpace ℝ (Fin n)} {ΔNext : ℝ} (hΔ : 0 < ΔNext)
    (hdist : ‖y₁ - xNext‖ ≤ ‖y₂ - xNext‖) :
    dfbgnDropScore ℓ y₁ xNext ΔNext ≤ dfbgnDropScore ℓ y₂ xNext ΔNext := by
  rw [dfbgnDropScore_def, dfbgnDropScore_def]
  have hs : 0 ≤ sSup ((fun x ↦ |ℓ x|) '' Metric.closedBall xNext ΔNext) :=
    Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _
  have hpow : ‖y₁ - xNext‖ ^ 4 / ΔNext ^ 4 ≤ ‖y₂ - xNext‖ ^ 4 / ΔNext ^ 4 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdist 4) (pow_pos hΔ 4).le
  exact mul_le_mul_of_nonneg_left (max_le_max_right 1 hpow) hs

/-- Supremum of `|c₀ + ⟪g, x - xNext⟫|` on the closed ball `B(xNext, ΔNext)` equals
`|c₀| + ΔNext * ‖g‖` whenever `0 ≤ ΔNext`. -/
theorem sSup_abs_affine_closedBall {n : ℕ} (c₀ : ℝ) (g xNext : EuclideanSpace ℝ (Fin n))
    {ΔNext : ℝ} (hΔ : 0 ≤ ΔNext) :
    sSup ((fun x ↦ |c₀ + ⟪g, x - xNext⟫_ℝ|) '' Metric.closedBall xNext ΔNext) =
      |c₀| + ΔNext * ‖g‖ := by
  have hne : ((fun x ↦ |c₀ + ⟪g, x - xNext⟫_ℝ|) '' Metric.closedBall xNext ΔNext).Nonempty :=
    ⟨|c₀|, xNext, Metric.mem_closedBall_self hΔ, by simp⟩
  have hupper : ∀ y ∈ (fun x ↦ |c₀ + ⟪g, x - xNext⟫_ℝ|) '' Metric.closedBall xNext ΔNext,
      y ≤ |c₀| + ΔNext * ‖g‖ := by
    rintro _ ⟨x, hx, rfl⟩
    have hdist : ‖x - xNext‖ ≤ ΔNext := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    calc |c₀ + ⟪g, x - xNext⟫_ℝ| ≤ |c₀| + |⟪g, x - xNext⟫_ℝ| := abs_add_le _ _
      _ ≤ |c₀| + ‖g‖ * ‖x - xNext‖ := add_le_add_right (abs_real_inner_le_norm _ _) _
      _ ≤ |c₀| + ‖g‖ * ΔNext := by gcongr
      _ = |c₀| + ΔNext * ‖g‖ := by ring
  refine le_antisymm (csSup_le hne hupper) (le_csSup ⟨|c₀| + ΔNext * ‖g‖, hupper⟩ ?_)
  by_cases hg : g = 0
  · exact ⟨xNext, Metric.mem_closedBall_self hΔ, by simp [hg]⟩
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    let s : ℝ := if 0 ≤ c₀ then 1 else -1
    have hs_abs : |s| = 1 := by by_cases hc : 0 ≤ c₀ <;> simp [s, hc]
    have hc_eq : c₀ = s * |c₀| := by
      by_cases hc : 0 ≤ c₀
      · simp [s, hc, abs_of_nonneg hc]
      · simp [s, hc, abs_of_neg (lt_of_not_ge hc)]
    let x := xNext + (s * ΔNext / ‖g‖) • g
    refine ⟨x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hx_sub : x - xNext = (s * ΔNext / ‖g‖) • g := by simp [x]
      rw [hx_sub, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, hs_abs, one_mul,
        abs_of_nonneg hΔ, abs_of_pos hg_pos, div_mul_cancel₀ _ hg_pos.ne']
    · dsimp only
      have hx_sub : x - xNext = (s * ΔNext / ‖g‖) • g := by simp [x]
      rw [hx_sub, inner_smul_right, real_inner_self_eq_norm_sq]
      have hval : c₀ + s * ΔNext / ‖g‖ * ‖g‖ ^ 2 = s * (|c₀| + ΔNext * ‖g‖) := by
        conv_lhs => rw [hc_eq]
        field_simp
      rw [hval, abs_mul, hs_abs, one_mul, abs_of_nonneg (by positivity)]

/-- Closed-form affine formula for `dfbgnDropScore` when `ℓ x = c₀ + ⟪g, x - xNext⟫_ℝ` and
`0 < ΔNext`. -/
theorem dfbgnDropScore_affine_eq {n : ℕ} (c₀ : ℝ)
    (g y xNext : EuclideanSpace ℝ (Fin n)) {ΔNext : ℝ} (hΔ : 0 < ΔNext) :
    dfbgnDropScore (fun x ↦ c₀ + ⟪g, x - xNext⟫_ℝ) y xNext ΔNext =
      (|c₀| + ΔNext * ‖g‖) * max (‖y - xNext‖ ^ 4 / ΔNext ^ 4) 1 := by
  rw [dfbgnDropScore_def, sSup_abs_affine_closedBall c₀ g xNext hΔ.le]

/-- Closed-form affine formula for `dfbgnDropScore` for any `ℓ` satisfying
`ℓ x = ℓ xNext + ⟪g, x - xNext⟫_ℝ` when `0 < ΔNext`. -/
theorem dfbgnDropScore_affine_apply_eq {n : ℕ} {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g xNext : EuclideanSpace ℝ (Fin n)} (hℓ : ∀ x, ℓ x = ℓ xNext + ⟪g, x - xNext⟫_ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {ΔNext : ℝ} (hΔ : 0 < ΔNext) :
    dfbgnDropScore ℓ y xNext ΔNext =
      (|ℓ xNext| + ΔNext * ‖g‖) * max (‖y - xNext‖ ^ 4 / ΔNext ^ 4) 1 := by
  have heq : ℓ = fun x ↦ ℓ xNext + ⟪g, x - xNext⟫_ℝ := funext hℓ
  rw [heq, dfbgnDropScore_affine_eq (ℓ xNext) g y xNext hΔ]
  simp

/-- Unitary-column matrices preserve Euclidean norms: `‖Q *ᵥ v‖ = ‖v‖`. -/
theorem norm_toLp_mulVec_of_isUnitaryCols {n p : ℕ} {Q : Matrix (Fin n) (Fin p) ℝ}
    (hQ : Q.IsUnitaryCols) (v : EuclideanSpace ℝ (Fin p)) :
    ‖WithLp.toLp 2 (Q *ᵥ v.ofLp)‖ = ‖v‖ := by
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hsq : ‖WithLp.toLp 2 (Q *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdot : (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQtQ,
        Matrix.one_mulVec]
    simpa only [Real.norm_eq_abs, sq_abs, ← sq, dotProduct] using hdot
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Closed-form subspace Lagrange drop score when `ℓ x = ⟪Q *ᵥ gHat, x - xNext⟫_ℝ` with `Q`
having orthonormal columns and `0 < ΔNext`. -/
theorem dfbgnDropScore_subspaceLagrange_eq {n p : ℕ}
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q.IsUnitaryCols)
    (gHat : EuclideanSpace ℝ (Fin p)) (y xNext : EuclideanSpace ℝ (Fin n))
    {ΔNext : ℝ} (hΔ : 0 < ΔNext) :
    dfbgnDropScore (fun x ↦ ⟪WithLp.toLp 2 (Q *ᵥ gHat.ofLp), x - xNext⟫_ℝ) y xNext ΔNext =
      (ΔNext * ‖gHat‖) * max (‖y - xNext‖ ^ 4 / ΔNext ^ 4) 1 := by
  simpa [norm_toLp_mulVec_of_isUnitaryCols hQ gHat] using
    dfbgnDropScore_affine_eq 0 (WithLp.toLp 2 (Q *ᵥ gHat.ofLp)) y xNext hΔ

/-- Linear Lagrange polynomials `ℓ_t x = ⟪Q *ᵥ (Rᵀ⁻¹).col t, x - xNext⟫_ℝ` for
`{xNext, y_1, …, y_p}` satisfy `ℓ_t xNext = 0`, `ℓ_t (y t') = δ_{t, t'}`, and the reduced-norm
drop score formula when `0 < ΔNext`. -/
theorem subspaceLagrange_interp {n p : ℕ}
    (xNext : EuclideanSpace ℝ (Fin n)) (y : Fin p → EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQR : (dispMatrix xNext y)ᵀ = Q * R) (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    {ΔNext : ℝ} (hΔ : 0 < ΔNext) (t : Fin p) :
    let gHat : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Rᵀ⁻¹.col t)
    let ℓ : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ ⟪WithLp.toLp 2 (Q *ᵥ gHat.ofLp), x - xNext⟫_ℝ
    ℓ xNext = 0 ∧ (∀ t' : Fin p, ℓ (y t') = if t' = t then 1 else 0) ∧
      dfbgnDropScore ℓ (y t) xNext ΔNext =
        (ΔNext * ‖gHat‖) * max (‖y t - xNext‖ ^ 4 / ΔNext ^ 4) 1 := by
  intro gHat ℓ
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hRt : IsUnit Rᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hR ⊢; simpa only [Matrix.det_transpose] using hR
  let _ : Invertible Rᵀ := hRt.invertible
  refine ⟨by simp [ℓ], fun t' ↦ ?_, dfbgnDropScore_subspaceLagrange_eq hQ gHat (y t) xNext hΔ⟩
  have hsub : y t' - xNext = WithLp.toLp 2 (Q *ᵥ R.col t') := sub_eq_toLp_mulVec_of_qr hQR t'
  dsimp [ℓ]; rw [hsub, PiLp.inner_apply]
  have hdot : (Q *ᵥ R.col t') ⬝ᵥ (Q *ᵥ gHat.ofLp) = R.col t' ⬝ᵥ gHat.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQtQ,
      Matrix.one_mulVec]
  calc ∑ i : Fin n, (WithLp.toLp 2 (Q *ᵥ R.col t')).ofLp i *
        (WithLp.toLp 2 (Q *ᵥ gHat.ofLp)).ofLp i
      = (Q *ᵥ R.col t') ⬝ᵥ (Q *ᵥ gHat.ofLp) := rfl
    _ = R.col t' ⬝ᵥ Rᵀ⁻¹.col t := hdot
    _ = (Rᵀ * Rᵀ⁻¹) t' t := by rw [Matrix.mul_apply]; rfl
    _ = (1 : Matrix (Fin p) (Fin p) ℝ) t' t := by rw [Matrix.mul_inv_of_invertible]
    _ = if t' = t then 1 else 0 := by simp [Matrix.one_apply]

end DropScore

section AdaptiveStopAndDropCount

open scoped Matrix.Norms.L2Operator

/-- Adaptive subspace-dimension stopping criterion (`\eqref{eq_adaptive_p}`, line 1295):
`‖gHat‖ / max ‖HHat‖ 1 ≥ α * Δ` using the `ℓ²` operator norm of `HHat`. -/
def IsAdaptiveStop {p : ℕ} (gHat : EuclideanSpace ℝ (Fin p))
    (HHat : Matrix (Fin p) (Fin p) ℝ) (Δ α : ℝ) : Prop :=
  α * Δ ≤ ‖gHat‖ / max ‖HHat‖ 1
theorem isAdaptiveStop_def {p : ℕ} (gHat : EuclideanSpace ℝ (Fin p))
    (HHat : Matrix (Fin p) (Fin p) ℝ) (Δ α : ℝ) :
    IsAdaptiveStop gHat HHat Δ α ↔ α * Δ ≤ ‖gHat‖ / max ‖HHat‖ 1 := Iff.rfl
@[simp, grind =] theorem isAdaptiveStop_iff {p : ℕ} (gHat : EuclideanSpace ℝ (Fin p))
    (HHat : Matrix (Fin p) (Fin p) ℝ) (Δ α : ℝ) :
    IsAdaptiveStop gHat HHat Δ α ↔ α * Δ * max ‖HHat‖ 1 ≤ ‖gHat‖ := by
  rw [isAdaptiveStop_def, le_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
/-- Matrix-norm-independent operator-norm characterization of `IsAdaptiveStop`. -/
theorem isAdaptiveStop_iff_opNorm {p : ℕ} (gHat : EuclideanSpace ℝ (Fin p))
    (HHat : Matrix (Fin p) (Fin p) ℝ) (Δ α : ℝ) :
    IsAdaptiveStop gHat HHat Δ α ↔
      α * Δ ≤ ‖gHat‖ / max ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) HHat‖ 1 := by
  rw [isAdaptiveStop_def, Matrix.l2_opNorm_toEuclideanCLM]

/-- Default adaptive `p` threshold parameter `α = 0.2 * (n - p) / n` (line 1296). -/
noncomputable def dfbgnAdaptiveAlpha (n p : ℕ) : ℝ :=
  (0.2 : ℝ) * ((n : ℝ) - (p : ℝ)) / (n : ℝ)
theorem dfbgnAdaptiveAlpha_def (n p : ℕ) :
    dfbgnAdaptiveAlpha n p = (0.2 : ℝ) * ((n : ℝ) - (p : ℝ)) / (n : ℝ) := rfl
/-- When `0 < n` and `p ≤ n`, `0 ≤ dfbgnAdaptiveAlpha n p`. -/
theorem dfbgnAdaptiveAlpha_nonneg {n p : ℕ} (hn : 0 < n) (hpn : p ≤ n) :
    0 ≤ dfbgnAdaptiveAlpha n p := by
  rw [dfbgnAdaptiveAlpha_def]
  have hsub : 0 ≤ (n : ℝ) - (p : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hpn)
  positivity
/-- When `p < n`, `0 < dfbgnAdaptiveAlpha n p`. -/
theorem dfbgnAdaptiveAlpha_pos {n p : ℕ} (hpn : p < n) : 0 < dfbgnAdaptiveAlpha n p := by
  rw [dfbgnAdaptiveAlpha_def]
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le p) hpn)
  have hsub : 0 < (n : ℝ) - (p : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hpn)
  positivity
/-- When `0 < n`, `dfbgnAdaptiveAlpha n p ≤ 0.2`. -/
theorem dfbgnAdaptiveAlpha_le {n p : ℕ} (hn : 0 < n) : dfbgnAdaptiveAlpha n p ≤ (0.2 : ℝ) := by
  rw [dfbgnAdaptiveAlpha_def, div_le_iff₀ (Nat.cast_pos.mpr hn)]
  nlinarith [Nat.cast_nonneg (α := ℝ) p]
@[simp, grind =] theorem dfbgnAdaptiveAlpha_self {n : ℕ} (hn : 0 < n) :
    dfbgnAdaptiveAlpha n n = 0 := by
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [dfbgnAdaptiveAlpha_def, div_eq_iff hnNe]; ring
/-- At full ambient dimension `p = n` (`0 < n`), the adaptive stopping criterion holds
unconditionally. -/
theorem isAdaptiveStop_of_full_dim (n : ℕ) (hn : 0 < n) (gHat : EuclideanSpace ℝ (Fin n))
    (HHat : Matrix (Fin n) (Fin n) ℝ) (Δ : ℝ) :
    IsAdaptiveStop gHat HHat Δ (dfbgnAdaptiveAlpha n n) := by
  rw [isAdaptiveStop_iff, dfbgnAdaptiveAlpha_self hn, zero_mul, zero_mul]
  exact norm_nonneg gHat

/-- Number of points dropped per iteration in Algorithm 3 (lines 1199, 1202):
`min (max pdrop 2) p` when `p < n` (`pLtN = true`), and `min (max pdrop 1) p` when `p = n`
(`pLtN = false`). -/
def dfbgnDropCount (p pdrop : ℕ) (pLtN : Bool) : ℕ :=
  if pLtN then min (max pdrop 2) p else min (max pdrop 1) p
theorem dfbgnDropCount_def (p pdrop : ℕ) (pLtN : Bool) :
    dfbgnDropCount p pdrop pLtN =
      if pLtN then min (max pdrop 2) p else min (max pdrop 1) p := rfl
@[simp, grind =] theorem dfbgnDropCount_true (p pdrop : ℕ) :
    dfbgnDropCount p pdrop true = min (max pdrop 2) p := rfl
@[simp, grind =] theorem dfbgnDropCount_false (p pdrop : ℕ) :
    dfbgnDropCount p pdrop false = min (max pdrop 1) p := rfl
/-- `dfbgnDropCount` never exceeds `p`. -/
theorem dfbgnDropCount_le (p pdrop : ℕ) (pLtN : Bool) : dfbgnDropCount p pdrop pLtN ≤ p := by
  cases pLtN <;> simp
/-- When `1 ≤ p`, at least one point is dropped. -/
theorem one_le_dfbgnDropCount {p : ℕ} (hp : 1 ≤ p) (pdrop : ℕ) (pLtN : Bool) :
    1 ≤ dfbgnDropCount p pdrop pLtN := by
  cases pLtN
  · simp only [dfbgnDropCount_false, le_min_iff]; exact ⟨le_max_right pdrop 1, hp⟩
  · simp only [dfbgnDropCount_true, le_min_iff]
    exact ⟨le_trans (by decide) (le_max_right pdrop 2), hp⟩
/-- When `2 ≤ p` and `p < n`, at least two points are dropped. -/
theorem two_le_dfbgnDropCount_true {p : ℕ} (hp : 2 ≤ p) (pdrop : ℕ) :
    2 ≤ dfbgnDropCount p pdrop true := by
  simp only [dfbgnDropCount_true, le_min_iff]
  exact ⟨le_max_right pdrop 2, hp⟩

/-- Default `p_drop` selection (Section 4.4): `1` on successful iterations (`succ = true`),
and `p / 10` on unsuccessful iterations (`succ = false`). -/
def dfbgnDefaultDrop (p : ℕ) (succ : Bool) : ℕ :=
  if succ then 1 else p / 10
theorem dfbgnDefaultDrop_def (p : ℕ) (succ : Bool) :
    dfbgnDefaultDrop p succ = if succ then 1 else p / 10 := rfl
@[simp, grind =] theorem dfbgnDefaultDrop_true (p : ℕ) : dfbgnDefaultDrop p true = 1 := rfl
@[simp, grind =] theorem dfbgnDefaultDrop_false (p : ℕ) : dfbgnDefaultDrop p false = p / 10 := rfl
/-- For `1 ≤ p`, `dfbgnDefaultDrop p succ ≤ p`. -/
theorem dfbgnDefaultDrop_le {p : ℕ} (hp : 1 ≤ p) (succ : Bool) :
    dfbgnDefaultDrop p succ ≤ p := by
  cases succ
  · simp only [dfbgnDefaultDrop_false]; exact Nat.div_le_self p 10
  · simpa using hp
/-- Bounds on the clamped default drop count in the subspace regime `2 ≤ p < n`. -/
theorem dfbgnDropCount_defaultDrop_true {p : ℕ} (hp : 2 ≤ p) (succ : Bool) :
    2 ≤ dfbgnDropCount p (dfbgnDefaultDrop p succ) true ∧
      dfbgnDropCount p (dfbgnDefaultDrop p succ) true ≤ p :=
  ⟨two_le_dfbgnDropCount_true hp _, dfbgnDropCount_le p _ true⟩
/-- Bounds on the clamped default drop count in the full-space regime `1 ≤ p = n`. -/
theorem dfbgnDropCount_defaultDrop_false {p : ℕ} (hp : 1 ≤ p) (succ : Bool) :
    1 ≤ dfbgnDropCount p (dfbgnDefaultDrop p succ) false ∧
      dfbgnDropCount p (dfbgnDefaultDrop p succ) false ≤ p :=
  ⟨one_le_dfbgnDropCount hp _ false, dfbgnDropCount_le p _ false⟩

end AdaptiveStopAndDropCount

section OrthogonalDirectionGeneration

/-- Orthogonal-complement projection `Ã = A - Q * (Qᵀ * A)` from Algorithm 5. -/
def projCompl {n p₁ q : ℕ} (Q : Matrix (Fin n) (Fin p₁) ℝ)
    (A : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin n) (Fin q) ℝ :=
  A - Q * (Qᵀ * A)
theorem projCompl_def {n p₁ q : ℕ} (Q : Matrix (Fin n) (Fin p₁) ℝ)
    (A : Matrix (Fin n) (Fin q) ℝ) : projCompl Q A = A - Q * (Qᵀ * A) := rfl
@[simp, grind =] theorem projCompl_eq_one_sub_mul {n p₁ q : ℕ}
    (Q : Matrix (Fin n) (Fin p₁) ℝ) (A : Matrix (Fin n) (Fin q) ℝ) :
    projCompl Q A = (1 - Q * Qᵀ) * A := by
  rw [projCompl_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- When `Q` has orthonormal columns, `Qᵀ * projCompl Q A = 0`. -/
theorem transpose_mul_projCompl_eq_zero {n p₁ q : ℕ}
    {Q : Matrix (Fin n) (Fin p₁) ℝ} (hQ : Q.IsUnitaryCols)
    (A : Matrix (Fin n) (Fin q) ℝ) : Qᵀ * projCompl Q A = 0 := by
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  rw [projCompl_def, Matrix.mul_sub, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul, sub_self]

/-- Columnwise orthogonality (`\eqref{eq_orthogonality}`, line 1383): every column of
`projCompl Q A` is orthogonal to every column of `Q` when `Q.IsUnitaryCols`. -/
theorem dotProduct_projCompl_col_eq_zero {n p₁ q : ℕ}
    {Q : Matrix (Fin n) (Fin p₁) ℝ} (hQ : Q.IsUnitaryCols)
    (A : Matrix (Fin n) (Fin q) ℝ) (i : Fin q) (j : Fin p₁) :
    (projCompl Q A).col i ⬝ᵥ Q.col j = 0 := by
  have h0 := congrFun (congrFun (transpose_mul_projCompl_eq_zero hQ A) j) i
  rw [Matrix.mul_apply, Matrix.zero_apply] at h0
  simpa only [dotProduct, Matrix.transpose_apply, Matrix.col_apply, mul_comm] using h0

/-- When `Q.IsUnitaryCols`, `1 - Q * Qᵀ` is idempotent. -/
theorem isIdempotent_one_sub_mul_transpose {n p₁ : ℕ}
    {Q : Matrix (Fin n) (Fin p₁) ℝ} (hQ : Q.IsUnitaryCols) :
    (1 - Q * Qᵀ) * (1 - Q * Qᵀ) = 1 - Q * Qᵀ := by
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_assoc Q Qᵀ (Q * Qᵀ), ← Matrix.mul_assoc Qᵀ Q Qᵀ, hQtQ, Matrix.one_mul,
    sub_self, sub_zero]

/-- When `Q.IsUnitaryCols`, `1 - Q * Qᵀ` is positive semidefinite. -/
theorem posSemidef_one_sub_mul_transpose {n p₁ : ℕ}
    {Q : Matrix (Fin n) (Fin p₁) ℝ} (hQ : Q.IsUnitaryCols) :
    (1 - Q * Qᵀ).PosSemidef := by
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - Q * Qᵀ
  have hP_symm : Pᴴ = P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [P, Matrix.transpose_sub, Matrix.transpose_mul]
  have hP_mul : Pᴴ * P = P := by rw [hP_symm]; exact isIdempotent_one_sub_mul_transpose hQ
  simpa only [hP_mul] using Matrix.posSemidef_conjTranspose_mul_self P

/-- When `Q.IsUnitaryCols`, `(1 - Q * Qᵀ).rank = n - p₁`. -/
theorem rank_one_sub_mul_transpose {n p₁ : ℕ}
    {Q : Matrix (Fin n) (Fin p₁) ℝ} (hQ : Q.IsUnitaryCols) :
    (1 - Q * Qᵀ).rank = n - p₁ := by
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hPQ : (1 - Q * Qᵀ) * Q = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQtQ, Matrix.mul_one, sub_self]
  have hsum := Matrix.rank_add_rank_add_rank_eq_card (1 - Q * Qᵀ) Q
    (0 : Matrix (Fin 0) (Fin n) ℝ) Qᵀ 0
    (isIdempotent_one_sub_mul_transpose hQ) hPQ
    (Matrix.zero_mul _) (Matrix.zero_mul _) (by simp)
  have hQ_rank : Q.rank = p₁ := by simpa using hQ.rank_eq_card
  rw [hQ_rank, Matrix.rank_zero, Fintype.card_fin] at hsum
  omega

/-- **Full column rank of projected Gaussian directions (``)**:
whenever `Q ∈ ℝ^{n × p₁}` has orthonormal columns and `p₁ + q ≤ n`,
`projCompl Q A = A - Q * (Qᵀ * A)` has full column rank `q` almost surely when
`A ~ stdGaussianMatrix n q`. -/
theorem ae_rank_projCompl_eq {n p₁ q : ℕ}
    {Q : Matrix (Fin n) (Fin p₁) ℝ} (hQ : Q.IsUnitaryCols) (hpq : p₁ + q ≤ n) :
    ∀ᵐ A ∂(TauCeti.Probability.stdGaussianMatrix n q), (projCompl Q A).rank = q := by
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - Q * Qᵀ
  have hP_psd : P.PosSemidef := posSemidef_one_sub_mul_transpose hQ
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_sub, Matrix.transpose_mul]
  have hP_idem : P * P = P := isIdempotent_one_sub_mul_transpose hQ
  have hmap : (TauCeti.Probability.stdGaussianMatrix n q).map (fun A ↦ P * A) =
      TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin n) (Fin q) ℝ) P 1 := by
    let Iq : Matrix (Fin q) (Fin q) ℝ := 1
    rw [show (fun A : Matrix (Fin n) (Fin q) ℝ ↦ P * A) = fun A ↦ P * A * Iq + 0 by
        funext A; simp [Iq],
      TauCeti.Probability.stdGaussianMatrix_def,
      TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0
        Matrix.PosSemidef.one Matrix.PosSemidef.one P Iq 0]
    simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.transpose_one, Iq, hP_symm,
      hP_idem]
  have hae := TauCeti.Probability.ae_rank_eq_min_matrixNormalMeasure_right_one
    (m := Fin n) (n := Fin q) hP_psd
  rw [← hmap] at hae
  have hmeas : Measurable (fun A : Matrix (Fin n) (Fin q) ℝ ↦ P * A) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hmin : min P.rank (Fintype.card (Fin q)) = q := by
    rw [rank_one_sub_mul_transpose hQ, Fintype.card_fin]; omega
  rw [hmin] at hae
  have hae' := (ae_map_iff hmeas.aemeasurable (Matrix.measurableSet_setOfPred_rank_eq q)).mp hae
  filter_upwards [hae'] with A hA
  simpa only [projCompl_eq_one_sub_mul] using hA

/-- Initialization case (`p₁ = 0`, `dfbgn.tex` lines 1190, 1368) of ``:
for `q ≤ n`, a standard Gaussian matrix `A ~ stdGaussianMatrix n q` has full column rank `q` almost
surely. -/
theorem ae_rank_stdGaussianMatrix_eq {n q : ℕ} (hqn : q ≤ n) :
    ∀ᵐ A ∂(TauCeti.Probability.stdGaussianMatrix n q), A.rank = q := by
  let Q0 : Matrix (Fin n) (Fin 0) ℝ := Matrix.of fun _ i ↦ Fin.elim0 i
  have hQ0 : Q0.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i; exact Fin.elim0 i
  filter_upwards [ae_rank_projCompl_eq hQ0 (by simpa using hqn)] with A hA
  have hpc : projCompl Q0 A = A := by
    rw [projCompl_def]
    have h0 : Q0 * (Q0ᵀ * A) = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [h0, sub_zero]
  rwa [hpc] at hA

/-- Horizontal concatenation of matrices `Q ∈ ℝ^{n × p₁}` and `Qtilde ∈ ℝ^{n × q}` indexed by
`Fin (p₁ + q)`. -/
def concatColsFin {n p₁ q : ℕ} (Q : Matrix (Fin n) (Fin p₁) ℝ)
    (Qtilde : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin n) (Fin (p₁ + q)) ℝ :=
  (Matrix.fromCols Q Qtilde).submatrix id finSumFinEquiv.symm

theorem concatColsFin_def {n p₁ q : ℕ} (Q : Matrix (Fin n) (Fin p₁) ℝ)
    (Qtilde : Matrix (Fin n) (Fin q) ℝ) :
    concatColsFin Q Qtilde = (Matrix.fromCols Q Qtilde).submatrix id finSumFinEquiv.symm := rfl

@[simp, grind =] theorem concatColsFin_castAdd {n p₁ q : ℕ} (Q : Matrix (Fin n) (Fin p₁) ℝ)
    (Qtilde : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) (j : Fin p₁) :
    concatColsFin Q Qtilde i (Fin.castAdd q j) = Q i j := by simp [concatColsFin, finSumFinEquiv]

@[simp, grind =] theorem concatColsFin_natAdd {n p₁ q : ℕ} (Q : Matrix (Fin n) (Fin p₁) ℝ)
    (Qtilde : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) (j : Fin q) :
    concatColsFin Q Qtilde i (Fin.natAdd p₁ j) = Qtilde i j := by
  simp [concatColsFin, finSumFinEquiv]

/-- Horizontal concatenation `Matrix.fromCols Q Qtilde` has orthonormal columns whenever `Q` and
`Qtilde` have orthonormal columns and `Qᵀ * Qtilde = 0`. -/
theorem isUnitaryCols_fromCols {n p₁ q : ℕ}
    {Q : Matrix (Fin n) (Fin p₁) ℝ} {Qtilde : Matrix (Fin n) (Fin q) ℝ}
    (hQ : Q.IsUnitaryCols) (hQt : Qtilde.IsUnitaryCols) (horth : Qᵀ * Qtilde = 0) :
    (Matrix.fromCols Q Qtilde).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ hQt ⊢
  have horthT : Qtildeᵀ * Q = 0 := by
    rw [← Matrix.transpose_transpose Q, ← Matrix.transpose_mul, horth, Matrix.transpose_zero]
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hQ, hQt, horth, horthT,
    Matrix.fromBlocks_one]

/-- The `Fin (p₁ + q)`-indexed concatenation `concatColsFin Q Qtilde` has orthonormal columns
whenever `Q` and `Qtilde` have orthonormal columns and `Qᵀ * Qtilde = 0`. -/
theorem isUnitaryCols_concatColsFin {n p₁ q : ℕ}
    {Q : Matrix (Fin n) (Fin p₁) ℝ} {Qtilde : Matrix (Fin n) (Fin q) ℝ}
    (hQ : Q.IsUnitaryCols) (hQt : Qtilde.IsUnitaryCols) (horth : Qᵀ * Qtilde = 0) :
    (concatColsFin Q Qtilde).IsUnitaryCols := by
  have hfc := isUnitaryCols_fromCols hQ hQt horth
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] at hfc ⊢
  ext a b
  have heq : ((concatColsFin Q Qtilde)ᵀ * concatColsFin Q Qtilde) a b =
      ((Matrix.fromCols Q Qtilde)ᵀ * Matrix.fromCols Q Qtilde)
        (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) := by
    simp only [concatColsFin_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq]
  simp only [heq, hfc, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- When `projCompl Q A` has full column rank `q`, its thin QR factor `Qtilde` has orthonormal
columns, satisfies `Qᵀ * Qtilde = 0`, and yields unitary-column horizontal concatenations. -/
theorem exists_orthogonal_thin_qr_of_projCompl {n p₁ q : ℕ}
    {Q : Matrix (Fin n) (Fin p₁) ℝ} (hQ : Q.IsUnitaryCols)
    {A : Matrix (Fin n) (Fin q) ℝ} (hrank : (projCompl Q A).rank = q) :
    ∃ (Qtilde : Matrix (Fin n) (Fin q) ℝ) (Rtilde : Matrix (Fin q) (Fin q) ℝ),
      Qtilde.IsUnitaryCols ∧ Rtilde.IsUpperTriangular ∧ (∀ j : Fin q, 0 < Rtilde j j) ∧
        IsUnit Rtilde ∧ projCompl Q A = Qtilde * Rtilde ∧ Qᵀ * Qtilde = 0 ∧
        (Matrix.fromCols Q Qtilde).IsUnitaryCols ∧ (concatColsFin Q Qtilde).IsUnitaryCols := by
  have hqn : q ≤ n := by
    have hle := (projCompl Q A).rank_le_card_height
    rw [hrank, Fintype.card_fin] at hle; exact hle
  obtain ⟨Qtilde, Rtilde, hQt, hRt_tri, _, hfac, hpos⟩ :=
    Matrix.exists_thin_qr_factorization hqn (projCompl Q A)
  have hRt_pos : ∀ j : Fin q, 0 < Rtilde j j := hpos hrank
  have hdet : IsUnit Rtilde.det := by
    rw [Matrix.det_of_isUpperTriangular hRt_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hRt_pos j).ne'
  have hRt_unit : IsUnit Rtilde := (Matrix.isUnit_iff_isUnit_det Rtilde).mpr hdet
  let _ : Invertible Rtilde := hRt_unit.invertible
  have horth : Qᵀ * Qtilde = 0 := by
    have h0 := transpose_mul_projCompl_eq_zero hQ A
    rw [hfac, ← Matrix.mul_assoc] at h0
    calc Qᵀ * Qtilde = (Qᵀ * Qtilde) * (Rtilde * Rtilde⁻¹) := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = ((Qᵀ * Qtilde) * Rtilde) * Rtilde⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  exact ⟨Qtilde, Rtilde, hQt, hRt_tri, hRt_pos, hRt_unit, hfac, horth,
    isUnitaryCols_fromCols hQ hQt horth, isUnitaryCols_concatColsFin hQ hQt horth⟩

/-- Almost-sure correctness of Algorithm 5 (`alg_dfbgn_add_points`): for `Q` with orthonormal
columns and `p₁ + q ≤ n`, `stdGaussianMatrix n q`-almost every `A` yields an orthonormal
extension `Qtilde` orthogonal to `Q` such that `[Q | Qtilde]` has orthonormal columns. -/
theorem ae_exists_orthogonal_thin_qr_projCompl {n p₁ q : ℕ}
    {Q : Matrix (Fin n) (Fin p₁) ℝ} (hQ : Q.IsUnitaryCols) (hpq : p₁ + q ≤ n) :
    ∀ᵐ A ∂(TauCeti.Probability.stdGaussianMatrix n q),
      ∃ (Qtilde : Matrix (Fin n) (Fin q) ℝ) (Rtilde : Matrix (Fin q) (Fin q) ℝ),
        Qtilde.IsUnitaryCols ∧ Rtilde.IsUpperTriangular ∧ (∀ j : Fin q, 0 < Rtilde j j) ∧
          IsUnit Rtilde ∧ projCompl Q A = Qtilde * Rtilde ∧ Qᵀ * Qtilde = 0 ∧
          (Matrix.fromCols Q Qtilde).IsUnitaryCols ∧ (concatColsFin Q Qtilde).IsUnitaryCols :=
  (ae_rank_projCompl_eq hQ hpq).mono fun _ hrank ↦
    exists_orthogonal_thin_qr_of_projCompl hQ hrank

end OrthogonalDirectionGeneration

/-! ### 2. Concrete non-degenerate management witnesses -/

section ManagementWitnesses

open scoped Matrix.Norms.L2Operator

/-- Concrete `n = 2` witness for `dfbgnDropScore` evaluating an affine Lagrange function on a
closed ball of radius `2`. -/
theorem dfbgnDropScore_fin2_witness :
    let xNext : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 0
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 4 else 0
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 3 else 4
    dfbgnDropScore (fun x ↦ 1 + ⟪g, x - xNext⟫_ℝ) y xNext 2 = 176 := by
  intro xNext y g
  have hg : ‖g‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖g.ofLp i‖ ^ 2 = 5 ^ 2 := by
      rw [Fin.sum_univ_two]; norm_num [g]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hy : ‖y - xNext‖ = 4 := by
    rw [EuclideanSpace.norm_eq]; simp [y, xNext]
  rw [dfbgnDropScore_affine_eq 1 g y xNext (by norm_num), hg, hy]; norm_num

/-- Concrete witness for `IsAdaptiveStop`, `dfbgnAdaptiveAlpha`, `dfbgnDropCount`, and
`dfbgnDefaultDrop` (`n = 100, p = 10`). -/
theorem adaptiveStop_dropCount_witness :
    let gHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 3 else 0
    let HHat : Matrix (Fin 2) (Fin 2) ℝ := 2 • 1
    dfbgnAdaptiveAlpha 100 10 = 0.18 ∧
      dfbgnDropCount 10 (dfbgnDefaultDrop 10 true) true = 2 ∧
      dfbgnDropCount 10 (dfbgnDefaultDrop 10 false) false = 1 ∧
      IsAdaptiveStop gHat HHat 1 1 ∧ ¬ IsAdaptiveStop gHat HHat 2 1 := by
  intro gHat HHat
  have hg : ‖gHat‖ = 3 := by rw [EuclideanSpace.norm_eq]; simp [gHat]
  have hH_norm : ‖HHat‖ = 2 := by
    have hdiag : (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Matrix.diagonal (fun _ ↦ (2 : ℝ)) := by
      ext i j; simp [Matrix.diagonal, Matrix.one_apply]
    rw [show HHat = Matrix.diagonal (fun _ ↦ (2 : ℝ)) from hdiag, Matrix.l2_opNorm_diagonal,
      Pi.norm_def]
    simp [Finset.sup_const]
  refine ⟨by norm_num [dfbgnAdaptiveAlpha], by decide, by decide, ?_, ?_⟩
  · rw [isAdaptiveStop_iff, hg, hH_norm]; norm_num
  · rw [isAdaptiveStop_iff, hg, hH_norm]; norm_num

/-- Concrete `n = 3, p₁ = 1, q = 1` witness for Algorithm 5 orthogonal complement projection and
concatenated unitary columns `[Q | Qtilde]`. -/
theorem projCompl_fin3_witness :
    let Q : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let A : Matrix (Fin 3) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then 5 else if i = 1 then 3 else 4
    let Qtilde : Matrix (Fin 3) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 1 then (3 / 5 : ℝ) else if i = 2 then (4 / 5 : ℝ) else 0
    Q.IsUnitaryCols ∧ Qᵀ * projCompl Q A = 0 ∧ (1 - Q * Qᵀ).rank = 2 ∧
      (projCompl Q A).rank = 1 ∧ Qtilde.IsUnitaryCols ∧ Qᵀ * Qtilde = 0 ∧
      (Matrix.fromCols Q Qtilde).IsUnitaryCols ∧ (concatColsFin Q Qtilde).IsUnitaryCols := by
  intro Q A Qtilde
  have hQ : Q.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i; fin_cases j; simp [Q, Matrix.mul_apply]
  have hQt : Qtilde.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i; fin_cases j
    simp [Qtilde, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have horth : Qᵀ * Qtilde = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [Q, Qtilde, Matrix.mul_apply, Fin.sum_univ_three]
  have hpc : projCompl Q A = (5 : ℝ) • Qtilde := by
    rw [projCompl_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, A, Qtilde, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hpc_rank : (projCompl Q A).rank = 1 := by
    rw [hpc, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (isUnit_iff_ne_zero.mpr (by norm_num : (5 : ℝ) ≠ 0)).mem_nonZeroDivisors]
    simpa using hQt.rank_eq_card
  exact ⟨hQ, transpose_mul_projCompl_eq_zero hQ A, rank_one_sub_mul_transpose hQ, hpc_rank,
    hQt, horth, isUnitaryCols_fromCols hQ hQt horth, isUnitaryCols_concatColsFin hQ hQt horth⟩

end ManagementWitnesses

end Papers.arxiv_2102_12016
