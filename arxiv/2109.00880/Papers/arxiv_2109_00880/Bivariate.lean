module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beenu Thomas, Chacko V M, "On a generalized
   Birnbaum Saunders Distribution", arXiv:2109.00880, https://arxiv.org/abs/2109.00880. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Density
public import PaperLib.Probability.WeakConvergence.MultivariateCdf
public import Papers.arxiv_2109_00880.Univariate

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Bivariate $\nu$-Birnbaum–Saunders Distribution

Formalization under standard Lean axioms of Sections 2.2 and 4 of Beenu Thomas and Chacko V. M.,
*On a generalized Birnbaum Saunders Distribution* (`arXiv:2109.00880v1`, lines 128–148 and
257–353), covering the standard bivariate normal correlation matrix and density, the bivariate
$\nu$-Birnbaum–Saunders forward/inverse diffeomorphisms on $(0, \infty)^2$, canonical joint
probability measure, joint cumulative distribution function, joint probability density function via
the two-dimensional Jacobian determinant, classical $\nu_1 = \nu_2 = 1/2$ specialization, marginal
laws and marginal density integrals, coordinatewise reciprocal transformations, and sample
likelihood and log-likelihood functions.

## Main declarations

- Standard bivariate normal: `bivCorrMatrix`, `det_bivCorrMatrix`, `posDef_bivCorrMatrix`,
  `posSemidef_bivCorrMatrix`, `inv_bivCorrMatrix`, `dotProduct_inv_bivCorrMatrix_mulVec`,
  `bivStdNormalMeasure`, `bivStdNormalPDFReal`,
  `multivariateGaussianPDFReal_eq_bivStdNormalPDFReal`, `map_eval_bivStdNormalMeasure`,
  `covariance_eval_bivStdNormalMeasure`, `map_neg_bivStdNormalMeasure`,
  `map_neg_fst_bivStdNormalMeasure`, `map_neg_snd_bivStdNormalMeasure`.
- Bivariate $\nu$-BS & classical BVBS laws: `bivNuBSInvTransform`, `bivNuBSTransform`,
  `bivNuBSMeasure`, `multivariateCdf_bivNuBSMeasure_of_pos`, `bivNuBSPDFReal`, `bivNuBSPDF`,
  `bivNuBSPDFReal_eq_bivStdNormalPDFReal_mul_deriv`, `bivNuBSMeasure_eq_withDensity`,
  `bvbsMeasure`, `bvbsPDFReal`, `bvbsPDF`, `multivariateCdf_bvbsMeasure_of_pos`,
  `bvbsPDFReal_of_pos`.
- Marginals: `map_fst_bivNuBSMeasure`, `map_snd_bivNuBSMeasure`, `HasLaw.fst_bivNuBSMeasure`,
  `HasLaw.snd_bivNuBSMeasure`, `setIntegral_Ioi_snd_bivNuBSPDFReal`, `integral_snd_bivNuBSPDFReal`,
  `setIntegral_Ioi_fst_bivNuBSPDFReal`, `integral_fst_bivNuBSPDFReal`.
- Reciprocal transformations: `map_inv_both_bivNuBSMeasure`, `map_inv_fst_bivNuBSMeasure`,
  `map_inv_snd_bivNuBSMeasure`, `HasLaw.inv_both_bivNuBSMeasure`, `HasLaw.inv_fst_bivNuBSMeasure`,
  `HasLaw.inv_snd_bivNuBSMeasure`, `map_inv_fst_bivNuBSMeasure_eq_same_corr_iff`,
  `map_inv_snd_bivNuBSMeasure_eq_same_corr_iff`.
- Estimation: `bivNuBSLikelihood`, `bivNuBSLikelihood_eq_of_pos`, `bivNuBSLogLikelihood`,
  `log_bivNuBSLikelihood_eq`, `bivNuBSLogLikelihood_zero_corr`.

## Source correspondence

- `main.tex` (`arXiv:2109.00880v1`):
  - Section 2.2, lines 128–148: `bvbsMeasure`, `bvbsPDFReal`, `bvbsPDF`,
    `multivariateCdf_bvbsMeasure_of_pos`, `bvbsPDFReal_of_pos`, `bvbsMeasure_eq_withDensity`.
  - Section 4, lines 257–296: `bivCorrMatrix`, `bivStdNormalMeasure`, `bivStdNormalPDFReal`,
    `bivNuBSInvTransform`, `bivNuBSTransform`, `bivNuBSMeasure`,
    `multivariateCdf_bivNuBSMeasure_of_pos`, `bivNuBSPDFReal`, `bivNuBSPDF`,
    `bivNuBSPDFReal_eq_bivStdNormalPDFReal_mul_deriv`, `bivNuBSMeasure_eq_withDensity`.
  - Section 4, Theorem 2, lines 297–320: `map_fst_bivNuBSMeasure`, `map_snd_bivNuBSMeasure`,
    `HasLaw.fst_bivNuBSMeasure`, `HasLaw.snd_bivNuBSMeasure`,
    `setIntegral_Ioi_snd_bivNuBSPDFReal`, `integral_snd_bivNuBSPDFReal`.
  - Section 4, Theorem 3, lines 322–330: `map_inv_both_bivNuBSMeasure`,
    `map_inv_fst_bivNuBSMeasure`, `map_inv_snd_bivNuBSMeasure`, `HasLaw.inv_both_bivNuBSMeasure`,
    `HasLaw.inv_fst_bivNuBSMeasure`, `HasLaw.inv_snd_bivNuBSMeasure`.
  - Section 4.0.1, lines 331–352: `bivNuBSLikelihood`, `bivNuBSLikelihood_eq_of_pos`,
    `bivNuBSLogLikelihood`, `log_bivNuBSLikelihood_eq`.

## Formalization Notes

Five discrepancies in Sections 2.2, 4, and 4.0.1 of `arXiv:2109.00880v1` are repaired and
accompanied by concrete counterexamples under $\alpha_i > 0$, $\beta_i > 0$, $0 < \nu_i < 1$,
$-1 < \rho < 1$, and $t_i > 0$:

1. **Section 2.2 classical BVBS cross-term (line 146)**: repeats $(\sqrt{t_1/\beta_1} -
   \sqrt{\beta_1/t_1})$ twice instead of pairing $(t_1, \beta_1)$ with $(t_2, \beta_2)$ (cf.
   lines 136, 163, 294); witnessed in `bvbsPDFReal_ne_repeated_first_coord_cross_term`.
2. **Section 4 intermediate derivative display (lines 289–290)**: writes a minus sign in
   $(t_2/\beta_2)^{\nu_2 - 1} - (\beta_2/t_2)^{\nu_2 + 1}$ before restoring the plus sign in line
   294; witnessed in `deriv_nuBSTransform_ne_minus_rpow`.
3. **Theorem 3 single-coordinate reciprocal correlation sign (lines 326–328)**: Parts (2) and (3)
   state correlation $+\rho$ rather than $-\rho$ when inverting exactly one coordinate ($Z_1
   \mapsto -Z_1$ or $Z_2 \mapsto -Z_2$ flips the correlation sign unless $\rho = 0$); repaired in
   `map_inv_fst_bivNuBSMeasure` and `map_inv_snd_bivNuBSMeasure`, and witnessed in
   `map_inv_fst_bivNuBSMeasure_eq_same_corr_iff`, `map_inv_snd_bivNuBSMeasure_eq_same_corr_iff`,
   `map_inv_fst_bivNuBSMeasure_ne_same_corr`, and `map_inv_snd_bivNuBSMeasure_ne_same_corr`.
4. **Section 4.0.1 likelihood cross-term exponents (lines 340–341)**: omits the $\nu_1$ and $\nu_2$
   exponents on $(\beta_1/t_{1i})$ and $(\beta_2/t_{2i})$ before restoring them in lines 350–351;
   witnessed in `bivNuBSLikelihood_ne_unexponentiated_cross_term`.
5. **Section 4.0.1 log-likelihood denominator brace grouping (line 349)**: places
   $((t_{2i}/\beta_2)^{\nu_2} - (\beta_2/t_{2i})^{\nu_2})^2$ inside the denominator of
   $1/\alpha_2^2$ rather than multiplying $1/\alpha_2^2$ in the numerator (cf. line 339);
   witnessed in `log_bivNuBSLikelihood_ne_denom_sq_typo`.
-/

public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2109_00880

private lemma measurable_toLp_fin2 {α : Type*} [MeasurableSpace α] {f₀ f₁ : α → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) :
    Measurable fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x] :=
  (WithLp.measurable_toLp 2 _).comp <| Measurable.of_eval fun i ↦ by
    fin_cases i
    · simpa using hf₀
    · simpa using hf₁

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### 1. Standard bivariate normal correlation matrix, density, and sign reflections -/

/-- Two-by-two correlation matrix with unit diagonal entries and off-diagonal correlation $\rho$. -/
def bivCorrMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Definitional expansion of `bivCorrMatrix`. -/
theorem bivCorrMatrix_def (ρ : ℝ) :
    bivCorrMatrix ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by rfl

@[simp, grind =]
theorem bivCorrMatrix_apply (ρ : ℝ) (i j : Fin 2) :
    bivCorrMatrix ρ i j = if i = j then 1 else ρ := by rfl

/-- Unit diagonal entries of `bivCorrMatrix ρ`. -/
theorem bivCorrMatrix_apply_same (ρ : ℝ) (i : Fin 2) : bivCorrMatrix ρ i i = 1 := by
  simp [bivCorrMatrix]

/-- Upper off-diagonal entry of `bivCorrMatrix ρ`. -/
theorem bivCorrMatrix_apply_zero_one (ρ : ℝ) : bivCorrMatrix ρ 0 1 = ρ := by simp [bivCorrMatrix]

/-- Lower off-diagonal entry of `bivCorrMatrix ρ`. -/
theorem bivCorrMatrix_apply_one_zero (ρ : ℝ) : bivCorrMatrix ρ 1 0 = ρ := by simp [bivCorrMatrix]

@[simp]
theorem bivCorrMatrix_zero : bivCorrMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bivCorrMatrix]

/-- Symmetry of `bivCorrMatrix ρ` for every $\rho \in \mathbb{R}$. -/
theorem bivCorrMatrix_isSymm (ρ : ℝ) : (bivCorrMatrix ρ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bivCorrMatrix]

/-- Hermitian property of `bivCorrMatrix ρ` over $\mathbb{R}$. -/
theorem bivCorrMatrix_isHermitian (ρ : ℝ) : (bivCorrMatrix ρ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bivCorrMatrix]

/-- Determinant formula $\det(\mathrm{bivCorrMatrix}(\rho)) = 1 - \rho^2$. -/
@[simp]
theorem det_bivCorrMatrix (ρ : ℝ) : (bivCorrMatrix ρ).det = 1 - ρ ^ 2 := by
  rw [Matrix.det_fin_two]; simp [bivCorrMatrix]; ring

/-- Strict positivity of $\det(\mathrm{bivCorrMatrix}(\rho))$ for $\rho \in (-1, 1)$. -/
theorem det_bivCorrMatrix_pos {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    0 < (bivCorrMatrix ρ).det := by
  rw [det_bivCorrMatrix]; nlinarith

private lemma dotProduct_bivCorrMatrix_mulVec (ρ : ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (bivCorrMatrix ρ *ᵥ x) = (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * (x 1) ^ 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, bivCorrMatrix]; ring

/-- Positive definiteness of `bivCorrMatrix ρ` for $-1 < \rho < 1$. -/
theorem posDef_bivCorrMatrix {ρ : ℝ} (hρ : -1 < ρ ∧ ρ < 1) : (bivCorrMatrix ρ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨bivCorrMatrix_isHermitian ρ, fun x hx ↦ ?_⟩
  change 0 < x ⬝ᵥ (bivCorrMatrix ρ *ᵥ x)
  rw [dotProduct_bivCorrMatrix_mulVec]
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [hx1]; simp [sq_pos_of_ne_zero hx0]
  · nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0 + ρ * x 1)]

/-- Exact characterization of positive definiteness of `bivCorrMatrix ρ`. -/
theorem posDef_bivCorrMatrix_iff {ρ : ℝ} :
    (bivCorrMatrix ρ).PosDef ↔ -1 < ρ ∧ ρ < 1 := by
  refine ⟨fun h ↦ ?_, posDef_bivCorrMatrix⟩
  have hdet := h.det_pos; rw [det_bivCorrMatrix] at hdet; exact ⟨by nlinarith, by nlinarith⟩

/-- Positive semidefiniteness of `bivCorrMatrix ρ` for $-1 \le \rho \le 1$. -/
theorem posSemidef_bivCorrMatrix {ρ : ℝ} (hρ : -1 ≤ ρ ∧ ρ ≤ 1) :
    (bivCorrMatrix ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨bivCorrMatrix_isHermitian ρ, fun x ↦ ?_⟩
  change 0 ≤ x ⬝ᵥ (bivCorrMatrix ρ *ᵥ x); rw [dotProduct_bivCorrMatrix_mulVec]
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  nlinarith [sq_nonneg (x 0 + ρ * x 1), sq_nonneg (x 1)]

/-- Exact characterization of positive semidefiniteness of `bivCorrMatrix ρ`. -/
theorem posSemidef_bivCorrMatrix_iff {ρ : ℝ} :
    (bivCorrMatrix ρ).PosSemidef ↔ -1 ≤ ρ ∧ ρ ≤ 1 := by
  refine ⟨fun h ↦ ?_, posSemidef_bivCorrMatrix⟩
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2
  have hplus : 0 ≤ (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (bivCorrMatrix ρ *ᵥ ![1, 1]) := hq ![1, 1]
  have hminus : 0 ≤ (![1, -1] : Fin 2 → ℝ) ⬝ᵥ (bivCorrMatrix ρ *ᵥ ![1, -1]) := hq ![1, -1]
  rw [dotProduct_bivCorrMatrix_mulVec] at hplus hminus
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hplus hminus
  exact ⟨by nlinarith, by nlinarith⟩

/-- Explicit inverse of `bivCorrMatrix ρ` for $-1 < \rho < 1$. -/
theorem inv_bivCorrMatrix {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    (bivCorrMatrix ρ)⁻¹ =
      (1 - ρ ^ 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -ρ := by
  have hdet : 1 - ρ ^ 2 ≠ 0 := (by nlinarith : 0 < 1 - ρ ^ 2).ne'
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [bivCorrMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hdet] <;> ring

/-- Quadratic form associated with `(bivCorrMatrix ρ)⁻¹` for $-1 < \rho < 1$. -/
theorem dotProduct_inv_bivCorrMatrix_mulVec {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (z : Fin 2 → ℝ) :
    z ⬝ᵥ ((bivCorrMatrix ρ)⁻¹ *ᵥ z) =
      ((z 0) ^ 2 + (z 1) ^ 2 - 2 * ρ * z 0 * z 1) / (1 - ρ ^ 2) := by
  rw [inv_bivCorrMatrix hρ₁ hρ₂]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Euclidean inner-product quadratic form of `(bivCorrMatrix ρ)⁻¹` for $-1 < \rho < 1$. -/
theorem inner_inv_bivCorrMatrix_toEuclideanLin {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, (bivCorrMatrix ρ)⁻¹.toEuclideanLin z⟫ =
      ((z 0) ^ 2 + (z 1) ^ 2 - 2 * ρ * (z 0) * (z 1)) / (1 - ρ ^ 2) := by
  have hinner : ⟪z, (bivCorrMatrix ρ)⁻¹.toEuclideanLin z⟫ =
      z.ofLp ⬝ᵥ ((bivCorrMatrix ρ)⁻¹ *ᵥ z.ofLp) := by
    simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hinner, dotProduct_inv_bivCorrMatrix_mulVec hρ₁ hρ₂]

/-- Standard bivariate normal Borel probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
def bivStdNormalMeasure (ρ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ProbabilityTheory.multivariateGaussian 0 (bivCorrMatrix ρ)

/-- Definitional expansion of `bivStdNormalMeasure`. -/
theorem bivStdNormalMeasure_def (ρ : ℝ) :
    bivStdNormalMeasure ρ = ProbabilityTheory.multivariateGaussian 0 (bivCorrMatrix ρ) := by rfl

instance isProbabilityMeasure_bivStdNormalMeasure (ρ : ℝ) :
    IsProbabilityMeasure (bivStdNormalMeasure ρ) := by rw [bivStdNormalMeasure_def]; infer_instance

/-- Classical real-valued joint probability density $\phi_2(u, v; \rho)$ of the standard bivariate
normal distribution with correlation $\rho$. -/
def bivStdNormalPDFReal (ρ u v : ℝ) : ℝ :=
  (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
    Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * (u ^ 2 + v ^ 2 - 2 * ρ * u * v))

/-- Definitional expansion of `bivStdNormalPDFReal`. -/
theorem bivStdNormalPDFReal_def (ρ u v : ℝ) :
    bivStdNormalPDFReal ρ u v = (1 / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))) *
      Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * (u ^ 2 + v ^ 2 - 2 * ρ * u * v)) := by rfl

@[fun_prop]
theorem measurable_bivStdNormalPDFReal (ρ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ bivStdNormalPDFReal ρ p.1 p.2 := by
  unfold bivStdNormalPDFReal; fun_prop

/-- Strict positivity of `bivStdNormalPDFReal ρ u v` for $-1 < \rho < 1$. -/
theorem bivStdNormalPDFReal_pos {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (u v : ℝ) :
    0 < bivStdNormalPDFReal ρ u v := by
  rw [bivStdNormalPDFReal_def]
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith); positivity

/-- Coordinate symmetry $\phi_2(v, u; \rho) = \phi_2(u, v; \rho)$. -/
theorem bivStdNormalPDFReal_swap (ρ u v : ℝ) :
    bivStdNormalPDFReal ρ v u = bivStdNormalPDFReal ρ u v := by
  rw [bivStdNormalPDFReal_def, bivStdNormalPDFReal_def]; congr 2; ring

/-- Joint sign-inversion symmetry $\phi_2(-u, -v; \rho) = \phi_2(u, v; \rho)$. -/
theorem bivStdNormalPDFReal_neg_neg (ρ u v : ℝ) :
    bivStdNormalPDFReal ρ (-u) (-v) = bivStdNormalPDFReal ρ u v := by
  rw [bivStdNormalPDFReal_def, bivStdNormalPDFReal_def]; congr 2; ring

/-- First-coordinate sign reflection $\phi_2(-u, v; \rho) = \phi_2(u, v; -\rho)$. -/
@[simp]
theorem bivStdNormalPDFReal_neg_left (ρ u v : ℝ) :
    bivStdNormalPDFReal ρ (-u) v = bivStdNormalPDFReal (-ρ) u v := by
  rw [bivStdNormalPDFReal_def, bivStdNormalPDFReal_def]; simp only [neg_sq]; congr 2; ring

/-- Second-coordinate sign reflection $\phi_2(u, -v; \rho) = \phi_2(u, v; -\rho)$. -/
@[simp]
theorem bivStdNormalPDFReal_neg_right (ρ u v : ℝ) :
    bivStdNormalPDFReal ρ u (-v) = bivStdNormalPDFReal (-ρ) u v := by
  rw [bivStdNormalPDFReal_def, bivStdNormalPDFReal_def]; simp only [neg_sq]; congr 2; ring

/-- Agreement of `TauCeti.Probability.multivariateGaussianPDFReal 0 (bivCorrMatrix ρ)` with
`bivStdNormalPDFReal ρ (z 0) (z 1)` for $-1 < \rho < 1$. -/
theorem multivariateGaussianPDFReal_eq_bivStdNormalPDFReal {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (bivCorrMatrix ρ) z =
      bivStdNormalPDFReal ρ (z 0) (z 1) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hpi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [show -(2 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
  have hdet : (bivCorrMatrix ρ).det ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
    rw [det_bivCorrMatrix, Real.sqrt_eq_rpow, ← Real.rpow_neg h1.le]; congr 1; ring
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 (bivCorrMatrix ρ)) z]
  dsimp only; rw [sub_zero, hpi, hdet, inner_inv_bivCorrMatrix_toEuclideanLin hρ₁ hρ₂ z,
    bivStdNormalPDFReal_def]
  congr 1
  · field_simp [Real.two_pi_pos.ne', (Real.sqrt_pos.mpr h1).ne']
  · congr 1; field_simp [h1.ne']

/-- Lebesgue density representation of `bivStdNormalMeasure ρ` via `bivStdNormalPDFReal` for
$-1 < \rho < 1$. -/
theorem bivStdNormalMeasure_eq_withDensity {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    bivStdNormalMeasure ρ =
      volume.withDensity (fun z ↦ ENNReal.ofReal (bivStdNormalPDFReal ρ (z 0) (z 1))) := by
  rw [bivStdNormalMeasure_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_bivCorrMatrix ⟨hρ₁, hρ₂⟩) 0]
  refine withDensity_congr_ae (Eventually.of_forall fun z ↦ ?_)
  rw [congrFun (TauCeti.Probability.multivariateGaussianPDF_def 0 (bivCorrMatrix ρ)) z]
  dsimp only; rw [multivariateGaussianPDFReal_eq_bivStdNormalPDFReal hρ₁ hρ₂ z]

/-- Marginal-conditional normal factorization of `bivStdNormalPDFReal ρ u v` for $-1 < \rho < 1$:
$\phi_2(u, v; \rho) = \phi(u) \cdot \phi_{\rho u, 1 - \rho^2}(v)$. -/
theorem bivStdNormalPDFReal_eq_mul_condGaussianPDFReal {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (u v : ℝ) :
    bivStdNormalPDFReal ρ u v =
      gaussianPDFReal 0 1 u * gaussianPDFReal (ρ * u) (1 - ρ ^ 2).toNNReal v := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  rw [bivStdNormalPDFReal_def, TauCeti.Probability.gaussianPDFReal_zero_one, gaussianPDFReal,
    Real.coe_toNNReal _ h1.le]
  have hsqrt : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * (1 - ρ ^ 2)) =
      2 * Real.pi * Real.sqrt (1 - ρ ^ 2) := by
    rw [Real.sqrt_mul Real.two_pi_pos.le, ← mul_assoc, Real.mul_self_sqrt Real.two_pi_pos.le]
  have hexp : Real.exp (-(u ^ 2 / 2)) * Real.exp (-(v - ρ * u) ^ 2 / (2 * (1 - ρ ^ 2))) =
      Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * (u ^ 2 + v ^ 2 - 2 * ρ * u * v)) := by
    rw [← Real.exp_add]; congr 1; field_simp [h1.ne']; ring
  rw [← hsqrt, ← hexp, one_div, mul_inv]; ring

/-- Each coordinate marginal of `bivStdNormalMeasure ρ` for $-1 \le \rho \le 1$ is standard normal
`gaussianReal 0 1`. -/
theorem map_eval_bivStdNormalMeasure {ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) (i : Fin 2) :
    (bivStdNormalMeasure ρ).map (fun z ↦ z i) = gaussianReal 0 1 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    (posSemidef_bivCorrMatrix ⟨hρ₁, hρ₂⟩) (i := i)
  simpa [bivStdNormalMeasure_def] using hmp.map_eq

/-- Covariance between the two coordinates of `bivStdNormalMeasure ρ` equals $\rho$ for
$-1 \le \rho \le 1$. -/
theorem covariance_eval_bivStdNormalMeasure {ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    cov[fun z ↦ z 0, fun z ↦ z 1; bivStdNormalMeasure ρ] = ρ := by
  rw [bivStdNormalMeasure_def,
    covariance_eval_multivariateGaussian (posSemidef_bivCorrMatrix ⟨hρ₁, hρ₂⟩) 0 1,
    bivCorrMatrix_apply_zero_one]

/-- Simultaneous sign negation $z \mapsto -z$ preserves `bivStdNormalMeasure ρ`. -/
@[simp]
theorem map_neg_bivStdNormalMeasure (ρ : ℝ) :
    (bivStdNormalMeasure ρ).map (fun z ↦ -z) = bivStdNormalMeasure ρ := by
  rw [bivStdNormalMeasure_def]; exact IsGaussian.map_neg_eq_self _ integral_id_multivariateGaussian

/-- Negating the first coordinate $z \mapsto (-z_0, z_1)$ maps `bivStdNormalMeasure ρ` to
`bivStdNormalMeasure (-ρ)`. -/
@[simp]
theorem map_neg_fst_bivStdNormalMeasure (ρ : ℝ) :
    (bivStdNormalMeasure ρ).map (fun z ↦ WithLp.toLp 2 ![-(z 0), z 1]) =
      bivStdNormalMeasure (-ρ) := by
  by_cases hρ : -1 ≤ ρ ∧ ρ ≤ 1
  · let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 0), z 1]) =
        fun z ↦ D.toEuclideanLin z + 0 := by
      ext z i; fin_cases i <;> simp [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    have hmat : D * bivCorrMatrix ρ * D.transpose = bivCorrMatrix (-ρ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, bivCorrMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    rw [bivStdNormalMeasure_def, bivStdNormalMeasure_def, hfun,
      TauCeti.Probability.map_affine_multivariateGaussian 0 (posSemidef_bivCorrMatrix hρ) D 0,
      map_zero, add_zero, hmat]
  · have hnot₁ : ¬ (bivCorrMatrix ρ).PosSemidef := mt posSemidef_bivCorrMatrix_iff.mp hρ
    have hnot₂ : ¬ (bivCorrMatrix (-ρ)).PosSemidef := by
      rw [posSemidef_bivCorrMatrix_iff]
      exact fun hneg ↦ hρ ⟨by linarith [hneg.2], by linarith [hneg.1]⟩
    have hm : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 0), z 1] :=
      measurable_toLp_fin2 (by fun_prop) (by fun_prop)
    rw [bivStdNormalMeasure_def, bivStdNormalMeasure_def,
      multivariateGaussian_of_not_posSemidef _ hnot₁,
      multivariateGaussian_of_not_posSemidef _ hnot₂, Measure.map_dirac' hm]
    congr 1; ext i; fin_cases i <;> simp

/-- Negating the second coordinate $z \mapsto (z_0, -z_1)$ maps `bivStdNormalMeasure ρ` to
`bivStdNormalMeasure (-ρ)`. -/
@[simp]
theorem map_neg_snd_bivStdNormalMeasure (ρ : ℝ) :
    (bivStdNormalMeasure ρ).map (fun z ↦ WithLp.toLp 2 ![z 0, -(z 1)]) =
      bivStdNormalMeasure (-ρ) := by
  have hm : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 0), z 1] :=
    measurable_toLp_fin2 (by fun_prop) (by fun_prop)
  have hcomp : (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![z 0, -(z 1)]) =
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ -w) ∘
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(z 0), z 1]) := by
    ext z i; fin_cases i <;> simp
  rw [hcomp, ← Measure.map_map (by fun_prop) hm, map_neg_fst_bivStdNormalMeasure,
    map_neg_bivStdNormalMeasure]

/-! ### 2. Bivariate $\nu$-BS diffeomorphisms, probability law, joint CDF, joint PDF, and BVBS -/

/-- Coordinatewise inverse bivariate $\nu$-Birnbaum–Saunders transformation mapping
`EuclideanSpace ℝ (Fin 2)` onto $(0, \infty)^2$. -/
def bivNuBSInvTransform (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    if i = 0 then nuBSInvTransform α₁ β₁ ν₁ (z 0) else nuBSInvTransform α₂ β₂ ν₂ (z 1)

/-- Definitional expansion of `bivNuBSInvTransform`. -/
theorem bivNuBSInvTransform_def (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂ z = WithLp.toLp 2 fun i ↦
      if i = 0 then nuBSInvTransform α₁ β₁ ν₁ (z 0) else nuBSInvTransform α₂ β₂ ν₂ (z 1) := by rfl

@[simp, grind =]
theorem bivNuBSInvTransform_apply_zero (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂ z 0 = nuBSInvTransform α₁ β₁ ν₁ (z 0) := by
  simp [bivNuBSInvTransform]

@[simp, grind =]
theorem bivNuBSInvTransform_apply_one (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂ z 1 = nuBSInvTransform α₂ β₂ ν₂ (z 1) := by
  simp [bivNuBSInvTransform]

@[fun_prop]
theorem continuous_bivNuBSInvTransform (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) :
    Continuous (bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_zero]
  · exact (continuous_nuBSInvTransform α₁ β₁ ν₁).comp (PiLp.continuous_apply 2 _ 0)
  · exact (continuous_nuBSInvTransform α₂ β₂ ν₂).comp (PiLp.continuous_apply 2 _ 1)

@[fun_prop]
theorem measurable_bivNuBSInvTransform (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) :
    Measurable (bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂) :=
  (continuous_bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂).measurable

/-- Coordinatewise forward bivariate $\nu$-Birnbaum–Saunders transformation on
`EuclideanSpace ℝ (Fin 2)`. -/
def bivNuBSTransform (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then nuBSTransform α₁ β₁ ν₁ (t 0) else nuBSTransform α₂ β₂ ν₂ (t 1)

/-- Definitional expansion of `bivNuBSTransform`. -/
theorem bivNuBSTransform_def (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂ t = WithLp.toLp 2 fun i ↦
      if i = 0 then nuBSTransform α₁ β₁ ν₁ (t 0) else nuBSTransform α₂ β₂ ν₂ (t 1) := by rfl

@[simp, grind =]
theorem bivNuBSTransform_apply_zero (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂ t 0 = nuBSTransform α₁ β₁ ν₁ (t 0) := by
  simp [bivNuBSTransform]

@[simp, grind =]
theorem bivNuBSTransform_apply_one (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂ t 1 = nuBSTransform α₂ β₂ ν₂ (t 1) := by
  simp [bivNuBSTransform]

@[fun_prop]
theorem measurable_bivNuBSTransform (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) :
    Measurable (bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_zero]
  · exact (measurable_nuBSTransform α₁ β₁ ν₁).comp (PiLp.continuous_apply 2 _ 0).measurable
  · exact (measurable_nuBSTransform α₂ β₂ ν₂).comp (PiLp.continuous_apply 2 _ 1).measurable

/-- Right-inverse identity `bivNuBSTransform ... (bivNuBSInvTransform ... z) = z` for positive
parameters. -/
@[simp]
theorem bivNuBSTransform_bivNuBSInvTransform {α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ} (hα₁ : 0 < α₁)
    (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂)
    (z : EuclideanSpace ℝ (Fin 2)) :
    bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂ (bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂ z) = z := by
  ext i; fin_cases i
  · simp [nuBSTransform_nuBSInvTransform hα₁ hβ₁ hν₁]
  · simp [nuBSTransform_nuBSInvTransform hα₂ hβ₂ hν₂]

/-- Left-inverse identity `bivNuBSInvTransform ... (bivNuBSTransform ... t) = t` on $(0, \infty)^2$.
-/
@[simp]
theorem bivNuBSInvTransform_bivNuBSTransform {α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ}
    {t : EuclideanSpace ℝ (Fin 2)} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (ht₀ : 0 < t 0) (ht₁ : 0 < t 1) :
    bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂ (bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂ t) = t := by
  ext i; fin_cases i
  · simp [nuBSInvTransform_nuBSTransform hα₁ hβ₁ hν₁ ht₀]
  · simp [nuBSInvTransform_nuBSTransform hα₂ hβ₂ hν₂ ht₁]

/-- Canonical Borel probability measure of the bivariate $\nu$-Birnbaum–Saunders distribution on
`EuclideanSpace ℝ (Fin 2)`. -/
def bivNuBSMeasure (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (bivStdNormalMeasure ρ).map (bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂)

/-- Definitional expansion of `bivNuBSMeasure`. -/
theorem bivNuBSMeasure_def (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) :
    bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ =
      (bivStdNormalMeasure ρ).map (bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂) := by rfl

instance isProbabilityMeasure_bivNuBSMeasure (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) :
    IsProbabilityMeasure (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) := by
  rw [bivNuBSMeasure_def]; infer_instance

/-- Pushing `bivNuBSMeasure` forward by `bivNuBSTransform` recovers `bivStdNormalMeasure ρ`. -/
theorem map_bivNuBSTransform_bivNuBSMeasure {α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ} (hα₁ : 0 < α₁)
    (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (ρ : ℝ) :
    (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).map (bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂) =
      bivStdNormalMeasure ρ := by
  rw [bivNuBSMeasure_def, Measure.map_map (measurable_bivNuBSTransform _ _ _ _ _ _)
    (measurable_bivNuBSInvTransform _ _ _ _ _ _)]
  have hid : bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂ ∘ bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂ = id := by
    ext z i
    rw [Function.comp_apply, bivNuBSTransform_bivNuBSInvTransform hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂, id_eq]
  rw [hid, Measure.map_id]

private lemma measurableSet_posQuadrant :
    MeasurableSet {t : EuclideanSpace ℝ (Fin 2) | 0 < t 0 ∧ 0 < t 1} :=
  (isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 0)).measurableSet.inter
    (isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ 1)).measurableSet

/-- Almost-sure positivity of both coordinates under `bivNuBSMeasure` when $\beta_1, \beta_2 > 0$.
-/
theorem ae_pos_bivNuBSMeasure {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    ∀ᵐ t ∂bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ, 0 < t 0 ∧ 0 < t 1 := by
  rw [bivNuBSMeasure_def,
    ae_map_iff (measurable_bivNuBSInvTransform _ _ _ _ _ _).aemeasurable measurableSet_posQuadrant]
  exact Eventually.of_forall fun z ↦
    ⟨by simp [nuBSInvTransform_pos hβ₁], by simp [nuBSInvTransform_pos hβ₂]⟩

/-- Joint cumulative distribution function of `bivNuBSMeasure` on $(0, \infty)^2$:
$F(t_0, t_1) = \Phi_2(\mathrm{bivNuBSTransform}(t); \rho)$. -/
theorem multivariateCdf_bivNuBSMeasure_of_pos {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    {t : EuclideanSpace ℝ (Fin 2)} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (ht₀ : 0 < t 0) (ht₁ : 0 < t 1) :
    ProbabilityTheory.multivariateCdf (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) t =
      ProbabilityTheory.multivariateCdf (bivStdNormalMeasure ρ)
        (bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂ t) := by
  rw [bivNuBSMeasure_def,
    ProbabilityTheory.multivariateCdf_map (measurable_bivNuBSInvTransform _ _ _ _ _ _).aemeasurable,
    ProbabilityTheory.multivariateCdf_def]
  congr 1; ext z
  simp only [Set.mem_ofPred_eq, ProbabilityTheory.mem_lowerOrthant_iff, Fin.forall_fin_two,
    bivNuBSInvTransform_apply_zero, bivNuBSInvTransform_apply_one,
    bivNuBSTransform_apply_zero, bivNuBSTransform_apply_one]
  refine and_congr ?_ ?_
  · refine Iff.trans ?_ (strictMono_nuBSInvTransform hα₁ hβ₁ hν₁).le_iff_le
    rw [nuBSInvTransform_nuBSTransform hα₁ hβ₁ hν₁ ht₀]
  · refine Iff.trans ?_ (strictMono_nuBSInvTransform hα₂ hβ₂ hν₂).le_iff_le
    rw [nuBSInvTransform_nuBSTransform hα₂ hβ₂ hν₂ ht₁]

/-- Joint cumulative distribution function of `bivNuBSMeasure` vanishes outside $(0, \infty)^2$
whenever $\beta_1, \beta_2 > 0$. -/
theorem multivariateCdf_bivNuBSMeasure_of_nonpos {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    {t : EuclideanSpace ℝ (Fin 2)} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (ht : t 0 ≤ 0 ∨ t 1 ≤ 0) :
    ProbabilityTheory.multivariateCdf (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) t = 0 := by
  rw [bivNuBSMeasure_def,
    ProbabilityTheory.multivariateCdf_map (measurable_bivNuBSInvTransform _ _ _ _ _ _).aemeasurable]
  have hemp : {z : EuclideanSpace ℝ (Fin 2) |
      ∀ i, bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂ z i ≤ t i} = ∅ := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Fin.forall_fin_two,
      bivNuBSInvTransform_apply_zero, bivNuBSInvTransform_apply_one]
    rcases ht with ht₀ | ht₁
    · exact fun h ↦ not_le_of_gt (ht₀.trans_lt (nuBSInvTransform_pos hβ₁ (z 0))) h.1
    · exact fun h ↦ not_le_of_gt (ht₁.trans_lt (nuBSInvTransform_pos hβ₂ (z 1))) h.2
  rw [hemp, measureReal_empty]

/-- Piecewise formula for the joint cumulative distribution function of `bivNuBSMeasure` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem multivariateCdf_bivNuBSMeasure_eq {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hν₂ : 0 < ν₂) (t : EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.multivariateCdf (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) t =
      if 0 < t 0 ∧ 0 < t 1 then
        ProbabilityTheory.multivariateCdf (bivStdNormalMeasure ρ)
          (bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂ t)
      else 0 := by
  by_cases ht : 0 < t 0 ∧ 0 < t 1
  · rw [ite_eq_left ht, multivariateCdf_bivNuBSMeasure_of_pos hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ ht.1 ht.2]
  · rw [ite_eq_right ht]; push Not at ht
    by_cases ht₀ : 0 < t 0
    · exact multivariateCdf_bivNuBSMeasure_of_nonpos hβ₁ hβ₂ (Or.inr (ht ht₀))
    · exact multivariateCdf_bivNuBSMeasure_of_nonpos hβ₁ hβ₂ (Or.inl (not_lt.mp ht₀))

/-- Real-valued joint probability density function of the bivariate $\nu$-Birnbaum–Saunders
distribution on `EuclideanSpace ℝ (Fin 2)`, vanishing outside the open positive quadrant. -/
def bivNuBSPDFReal (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < t 0 ∧ 0 < t 1 then
    (ν₁ * ν₂ / (2 * Real.pi * α₁ * α₂ * β₁ * β₂ * Real.sqrt (1 - ρ ^ 2))) *
      ((t 0 / β₁) ^ (ν₁ - 1) + (β₁ / t 0) ^ (ν₁ + 1)) *
      ((t 1 / β₂) ^ (ν₂ - 1) + (β₂ / t 1) ^ (ν₂ + 1)) *
      Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
        ((1 / α₁ ^ 2) * ((t 0 / β₁) ^ ν₁ - (β₁ / t 0) ^ ν₁) ^ 2 +
          (1 / α₂ ^ 2) * ((t 1 / β₂) ^ ν₂ - (β₂ / t 1) ^ ν₂) ^ 2 -
          (2 * ρ / (α₁ * α₂)) * ((t 0 / β₁) ^ ν₁ - (β₁ / t 0) ^ ν₁) *
            ((t 1 / β₂) ^ ν₂ - (β₂ / t 1) ^ ν₂)))
  else 0

/-- `ℝ≥0∞`-valued joint probability density function of the bivariate $\nu$-Birnbaum–Saunders
distribution. -/
def bivNuBSPDF (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ENNReal.ofReal (bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t)

/-- Definitional expansion of `bivNuBSPDFReal`. -/
theorem bivNuBSPDFReal_def (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t =
      if 0 < t 0 ∧ 0 < t 1 then
        (ν₁ * ν₂ / (2 * Real.pi * α₁ * α₂ * β₁ * β₂ * Real.sqrt (1 - ρ ^ 2))) *
          ((t 0 / β₁) ^ (ν₁ - 1) + (β₁ / t 0) ^ (ν₁ + 1)) *
          ((t 1 / β₂) ^ (ν₂ - 1) + (β₂ / t 1) ^ (ν₂ + 1)) *
          Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
            ((1 / α₁ ^ 2) * ((t 0 / β₁) ^ ν₁ - (β₁ / t 0) ^ ν₁) ^ 2 +
              (1 / α₂ ^ 2) * ((t 1 / β₂) ^ ν₂ - (β₂ / t 1) ^ ν₂) ^ 2 -
              (2 * ρ / (α₁ * α₂)) * ((t 0 / β₁) ^ ν₁ - (β₁ / t 0) ^ ν₁) *
                ((t 1 / β₂) ^ ν₂ - (β₂ / t 1) ^ ν₂)))
      else 0 := by rfl

/-- Definitional expansion of `bivNuBSPDF`. -/
theorem bivNuBSPDF_def (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    bivNuBSPDF α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t =
      ENNReal.ofReal (bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t) := by rfl

/-- Explicit joint density formula on the open positive quadrant $t_0 > 0, t_1 > 0$. -/
theorem bivNuBSPDFReal_of_pos {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ} {t : EuclideanSpace ℝ (Fin 2)}
    (ht₀ : 0 < t 0) (ht₁ : 0 < t 1) :
    bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t =
      (ν₁ * ν₂ / (2 * Real.pi * α₁ * α₂ * β₁ * β₂ * Real.sqrt (1 - ρ ^ 2))) *
        ((t 0 / β₁) ^ (ν₁ - 1) + (β₁ / t 0) ^ (ν₁ + 1)) *
        ((t 1 / β₂) ^ (ν₂ - 1) + (β₂ / t 1) ^ (ν₂ + 1)) *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
          ((1 / α₁ ^ 2) * ((t 0 / β₁) ^ ν₁ - (β₁ / t 0) ^ ν₁) ^ 2 +
            (1 / α₂ ^ 2) * ((t 1 / β₂) ^ ν₂ - (β₂ / t 1) ^ ν₂) ^ 2 -
            (2 * ρ / (α₁ * α₂)) * ((t 0 / β₁) ^ ν₁ - (β₁ / t 0) ^ ν₁) *
              ((t 1 / β₂) ^ ν₂ - (β₂ / t 1) ^ ν₂))) := by
  rw [bivNuBSPDFReal_def, ite_eq_left ⟨ht₀, ht₁⟩]

/-- `bivNuBSPDFReal` vanishes outside the open positive quadrant. -/
theorem bivNuBSPDFReal_of_not_pos {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ} {t : EuclideanSpace ℝ (Fin 2)}
    (ht : ¬ (0 < t 0 ∧ 0 < t 1)) : bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t = 0 := by
  rw [bivNuBSPDFReal_def, ite_eq_right ht]

@[fun_prop]
theorem measurable_bivNuBSPDFReal (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) :
    Measurable (bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) := by
  unfold bivNuBSPDFReal; exact Measurable.ite measurableSet_posQuadrant (by fun_prop) (by fun_prop)

@[fun_prop]
theorem measurable_bivNuBSPDF (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) :
    Measurable (bivNuBSPDF α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) :=
  (measurable_bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).ennreal_ofReal

/-- Strict positivity of `bivNuBSPDFReal` on $(0, \infty)^2$ for valid parameters. -/
theorem bivNuBSPDFReal_pos {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ} {t : EuclideanSpace ℝ (Fin 2)}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hν₂ : 0 < ν₂) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (ht₀ : 0 < t 0) (ht₁ : 0 < t 1) :
    0 < bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t := by
  rw [bivNuBSPDFReal_of_pos ht₀ ht₁]
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have := Real.rpow_pos_of_pos (div_pos ht₀ hβ₁) (ν₁ - 1)
  have := Real.rpow_pos_of_pos (div_pos hβ₁ ht₀) (ν₁ + 1)
  have := Real.rpow_pos_of_pos (div_pos ht₁ hβ₂) (ν₂ - 1)
  have := Real.rpow_pos_of_pos (div_pos hβ₂ ht₁) (ν₂ + 1); positivity

/-- Nonnegativity of `bivNuBSPDFReal` everywhere for valid parameters. -/
theorem bivNuBSPDFReal_nonneg {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hν₂ : 0 < ν₂) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (t : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t := by
  by_cases ht : 0 < t 0 ∧ 0 < t 1
  · exact (bivNuBSPDFReal_pos hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂ ht.1 ht.2).le
  · rw [bivNuBSPDFReal_of_not_pos ht]

/-- Discrepancy witness for the intermediate minus sign in the derivative of the second coordinate
transform: at $(\alpha_2, \beta_2, \nu_2, t_2) = (1, 1, 1/2, 1)$, the true derivative equals $1$,
whereas replacing $+$ by $-$ yields $0$. -/
theorem deriv_nuBSTransform_ne_minus_rpow :
    deriv (nuBSTransform 1 1 (1 / 2)) 1 = 1 ∧
      ((1 / 2 : ℝ) / (1 * 1)) * ((1 / 1 : ℝ) ^ ((1 : ℝ) / 2 - 1) -
        (1 / 1 : ℝ) ^ ((1 : ℝ) / 2 + 1)) = 0 ∧
      deriv (nuBSTransform 1 1 (1 / 2)) 1 ≠
        ((1 / 2 : ℝ) / (1 * 1)) * ((1 / 1 : ℝ) ^ ((1 : ℝ) / 2 - 1) -
          (1 / 1 : ℝ) ^ ((1 : ℝ) / 2 + 1)) := by
  have hd : deriv (nuBSTransform 1 1 (1 / 2)) 1 = 1 := by
    rw [(hasDerivAt_nuBSTransform (α := 1) (ν := 1 / 2) zero_lt_one zero_lt_one).deriv]; norm_num
  exact ⟨hd, by norm_num, by rw [hd]; norm_num⟩

/-- Jacobian factorization of `bivNuBSPDFReal` on $(0, \infty)^2$ into `bivStdNormalPDFReal`
evaluated at the coordinate transforms times the product of univariate derivatives. -/
theorem bivNuBSPDFReal_eq_bivStdNormalPDFReal_mul_deriv {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    {t : EuclideanSpace ℝ (Fin 2)} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : 0 < β₂) (ht₀ : 0 < t 0) (ht₁ : 0 < t 1) :
    bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t =
      bivStdNormalPDFReal ρ (nuBSTransform α₁ β₁ ν₁ (t 0)) (nuBSTransform α₂ β₂ ν₂ (t 1)) *
        deriv (nuBSTransform α₁ β₁ ν₁) (t 0) * deriv (nuBSTransform α₂ β₂ ν₂) (t 1) := by
  rw [bivNuBSPDFReal_of_pos ht₀ ht₁, (hasDerivAt_nuBSTransform hβ₁ ht₀).deriv,
    (hasDerivAt_nuBSTransform hβ₂ ht₁).deriv, bivStdNormalPDFReal_def,
    nuBSTransform_def, nuBSTransform_def]
  have hexp : (((t 0 / β₁) ^ ν₁ - (β₁ / t 0) ^ ν₁) / α₁) ^ 2 +
      (((t 1 / β₂) ^ ν₂ - (β₂ / t 1) ^ ν₂) / α₂) ^ 2 -
      2 * ρ * (((t 0 / β₁) ^ ν₁ - (β₁ / t 0) ^ ν₁) / α₁) *
        (((t 1 / β₂) ^ ν₂ - (β₂ / t 1) ^ ν₂) / α₂) =
      (1 / α₁ ^ 2) * ((t 0 / β₁) ^ ν₁ - (β₁ / t 0) ^ ν₁) ^ 2 +
        (1 / α₂ ^ 2) * ((t 1 / β₂) ^ ν₂ - (β₂ / t 1) ^ ν₂) ^ 2 -
        (2 * ρ / (α₁ * α₂)) * ((t 0 / β₁) ^ ν₁ - (β₁ / t 0) ^ ν₁) *
          ((t 1 / β₂) ^ ν₂ - (β₂ / t 1) ^ ν₂) := by field_simp [hα₁.ne', hα₂.ne']
  rw [hexp]; ring

private lemma hasFDerivAt_bivNuBSTransform {α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ}
    {t : EuclideanSpace ℝ (Fin 2)} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (ht₀ : 0 < t 0) (ht₁ : 0 < t 1) :
    HasFDerivAt (bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂) (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then deriv (nuBSTransform α₁ β₁ ν₁) (t 0)
        else deriv (nuBSTransform α₂ β₂ ν₂) (t 1))) t := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i; rw [hasFDerivWithinAt_univ]; fin_cases i
  · have hd0 := (hasDerivAt_nuBSTransform (α := α₁) (ν := ν₁) hβ₁ ht₀).differentiableAt.hasDerivAt
    convert hd0.comp_hasFDerivAt t (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 t 0) using 1
    · ext y; simp [bivNuBSTransform]
    · ext y; simp [ContinuousLinearMap.comp_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  · have hd1 := (hasDerivAt_nuBSTransform (α := α₂) (ν := ν₂) hβ₂ ht₁).differentiableAt.hasDerivAt
    convert hd1.comp_hasFDerivAt t (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 t 1) using 1
    · ext y; simp [bivNuBSTransform]
    · ext y; simp [ContinuousLinearMap.comp_apply, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Exact Lebesgue density representation
`bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ = volume.withDensity (bivNuBSPDF α₁ β₁ ν₁ α₂ β₂ ν₂ ρ)` on
`EuclideanSpace ℝ (Fin 2)` for $\alpha_i, \beta_i, \nu_i > 0$ and $-1 < \rho < 1$. -/
theorem bivNuBSMeasure_eq_withDensity {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ =
      volume.withDensity (bivNuBSPDF α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) := by
  ext s hs
  let g := bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂
  let h := bivNuBSTransform α₁ β₁ ν₁ α₂ β₂ ν₂
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {t | 0 < t 0 ∧ 0 < t 1}
  have hg_meas : Measurable g := measurable_bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂
  rw [bivNuBSMeasure_def, bivStdNormalMeasure_eq_withDensity hρ₁ hρ₂,
    Measure.map_apply hg_meas hs, withDensity_apply _ (hg_meas hs), withDensity_apply _ hs]
  have himg : h '' (s ∩ U) = g ⁻¹' s := by
    ext z; refine ⟨?_, fun hzs ↦ ⟨g z, ⟨hzs, by simp [g, nuBSInvTransform_pos hβ₁],
      by simp [g, nuBSInvTransform_pos hβ₂]⟩,
      bivNuBSTransform_bivNuBSInvTransform hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ z⟩⟩
    rintro ⟨t, ⟨hts, htU⟩, rfl⟩
    simpa [g, h, bivNuBSInvTransform_bivNuBSTransform hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ htU.1 htU.2] using hts
  have hinj : InjOn h (s ∩ U) := fun x hx y hy hxy ↦ by
    rw [← bivNuBSInvTransform_bivNuBSTransform hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hx.2.1 hx.2.2,
      ← bivNuBSInvTransform_bivNuBSTransform hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hy.2.1 hy.2.2]
    exact congrArg g hxy
  let f' : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i : Fin 2 ↦
      if i = 0 then deriv (nuBSTransform α₁ β₁ ν₁) (t 0)
      else deriv (nuBSTransform α₂ β₂ ν₂) (t 1))
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (hs.inter measurableSet_posQuadrant)
    (fun t ht ↦ (hasFDerivAt_bivNuBSTransform hβ₁ hβ₂ ht.2.1 ht.2.2).hasFDerivWithinAt) hinj]
  have hunion : (s ∩ U) ∪ (s \ U) = s := inter_union_sdiff s U
  conv_rhs => rw [← hunion, lintegral_union (hs.diff measurableSet_posQuadrant)
    (disjoint_sdiff_self_right.mono_left inter_subset_right)]
  have hzero : ∫⁻ t in s \ U, bivNuBSPDF α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t = 0 :=
    setLIntegral_eq_zero (hs.diff measurableSet_posQuadrant) fun t ht ↦ by
      simp [bivNuBSPDF, bivNuBSPDFReal_of_not_pos ht.2]
  rw [hzero, add_zero]
  refine setLIntegral_congr_fun (hs.inter measurableSet_posQuadrant) fun t ht ↦ ?_
  have hd0_pos := deriv_nuBSTransform_pos hα₁ hβ₁ hν₁ ht.2.1
  have hd1_pos := deriv_nuBSTransform_pos hα₂ hβ₂ hν₂ ht.2.2
  have hdet : (f' t).det =
      deriv (nuBSTransform α₁ β₁ ν₁) (t 0) * deriv (nuBSTransform α₂ β₂ ν₂) (t 1) := by
    simp [f', Fin.prod_univ_two]
  rw [hdet, abs_of_pos (mul_pos hd0_pos hd1_pos),
    ← ENNReal.ofReal_mul (mul_pos hd0_pos hd1_pos).le]
  simp only [bivNuBSTransform_apply_zero, bivNuBSTransform_apply_one, bivNuBSPDF_def]
  rw [bivNuBSPDFReal_eq_bivStdNormalPDFReal_mul_deriv hα₁ hβ₁ hα₂ hβ₂ ht.2.1 ht.2.2]
  congr 1; ring

/-- Any random vector with law `bivNuBSMeasure` for $\alpha_i, \beta_i, \nu_i > 0$ and
$-1 < \rho < 1$ admits a Lebesgue probability density. -/
theorem HasLaw.hasPDF_of_bivNuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → EuclideanSpace ℝ (Fin 2)} {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hT : HasLaw T (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) P) : HasPDF T P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_bivNuBSPDF α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).aemeasurable
    (bivNuBSMeasure_eq_withDensity hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂ ▸ hT)

/-- Almost-everywhere identification of `pdf T P` with `bivNuBSPDF`. -/
theorem HasLaw.pdf_ae_eq_bivNuBSPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → EuclideanSpace ℝ (Fin 2)} {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (hT : HasLaw T (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) P) :
    pdf T P =ᵐ[volume] bivNuBSPDF α₁ β₁ ν₁ α₂ β₂ ν₂ ρ :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_bivNuBSPDF α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).aemeasurable
    (bivNuBSMeasure_eq_withDensity hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂ ▸ hT)

/-- Normalization `∫⁻ t, bivNuBSPDF α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t = 1` for valid parameters. -/
@[simp]
theorem lintegral_bivNuBSPDF_eq_one {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    ∫⁻ t, bivNuBSPDF α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t = 1 := by
  have h := measure_univ (μ := bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ)
  rwa [bivNuBSMeasure_eq_withDensity hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h

/-- Lebesgue integrability of `bivNuBSPDFReal` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_bivNuBSPDFReal {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    Integrable (bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) :=
  TauCeti.Probability.integrable_of_eq_withDensity
    (bivNuBSMeasure_eq_withDensity hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂)
    (measurable_bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).aemeasurable
    (ae_of_all _ (bivNuBSPDFReal_nonneg hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂))

/-- Bochner integral normalization `∫ t, bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t = 1`. -/
@[simp]
theorem integral_bivNuBSPDFReal_eq_one {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    ∫ t, bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ t = 1 := by
  have h := lintegral_bivNuBSPDF_eq_one hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂
  simp_rw [bivNuBSPDF_def] at h
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_bivNuBSPDFReal hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂)
    (ae_of_all _ (bivNuBSPDFReal_nonneg hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂)),
    ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (bivNuBSPDFReal_nonneg hα₁ hβ₁ hν₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂)) zero_le_one).mp h

/-- At zero correlation $\rho = 0$, `bivNuBSPDFReal` factors as the product of the two univariate
densities `nuBSPDFReal`. -/
theorem bivNuBSPDFReal_zero_corr {α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (t : EuclideanSpace ℝ (Fin 2)) :
    bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ 0 t =
      nuBSPDFReal α₁ β₁ ν₁ (t 0) * nuBSPDFReal α₂ β₂ ν₂ (t 1) := by
  by_cases ht : 0 < t 0 ∧ 0 < t 1
  · have hv1 : (1 - (0 : ℝ) ^ 2).toNNReal = 1 := by norm_num
    rw [bivNuBSPDFReal_eq_bivStdNormalPDFReal_mul_deriv hα₁ hβ₁ hα₂ hβ₂ ht.1 ht.2,
      bivStdNormalPDFReal_eq_mul_condGaussianPDFReal (by norm_num) (by norm_num), zero_mul, hv1,
      nuBSPDFReal_eq_gaussianPDFReal_mul_deriv hα₁ hβ₁ ht.1,
      nuBSPDFReal_eq_gaussianPDFReal_mul_deriv hα₂ hβ₂ ht.2,
      (hasDerivAt_nuBSTransform hβ₁ ht.1).deriv, (hasDerivAt_nuBSTransform hβ₂ ht.2).deriv]; ring
  · rw [bivNuBSPDFReal_of_not_pos ht]; push Not at ht
    by_cases ht₀ : 0 < t 0
    · rw [nuBSPDFReal_of_nonpos (ht ht₀), mul_zero]
    · rw [nuBSPDFReal_of_nonpos (not_lt.mp ht₀), zero_mul]

/-- Classical five-parameter bivariate Birnbaum–Saunders probability measure ($\nu_i = 1/2$). -/
def bvbsMeasure (α₁ β₁ α₂ β₂ ρ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  bivNuBSMeasure α₁ β₁ (1 / 2) α₂ β₂ (1 / 2) ρ

/-- Classical five-parameter bivariate Birnbaum–Saunders real-valued joint density. -/
def bvbsPDFReal (α₁ β₁ α₂ β₂ ρ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bivNuBSPDFReal α₁ β₁ (1 / 2) α₂ β₂ (1 / 2) ρ t

/-- Classical five-parameter bivariate Birnbaum–Saunders `ℝ≥0∞`-valued joint density. -/
def bvbsPDF (α₁ β₁ α₂ β₂ ρ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  bivNuBSPDF α₁ β₁ (1 / 2) α₂ β₂ (1 / 2) ρ t

/-- Definitional expansion of `bvbsMeasure`. -/
theorem bvbsMeasure_def (α₁ β₁ α₂ β₂ ρ : ℝ) :
    bvbsMeasure α₁ β₁ α₂ β₂ ρ = bivNuBSMeasure α₁ β₁ (1 / 2) α₂ β₂ (1 / 2) ρ := by rfl

/-- Definitional expansion of `bvbsPDFReal`. -/
theorem bvbsPDFReal_def (α₁ β₁ α₂ β₂ ρ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    bvbsPDFReal α₁ β₁ α₂ β₂ ρ t = bivNuBSPDFReal α₁ β₁ (1 / 2) α₂ β₂ (1 / 2) ρ t := by rfl

/-- Definitional expansion of `bvbsPDF`. -/
theorem bvbsPDF_def (α₁ β₁ α₂ β₂ ρ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    bvbsPDF α₁ β₁ α₂ β₂ ρ t = bivNuBSPDF α₁ β₁ (1 / 2) α₂ β₂ (1 / 2) ρ t := by rfl

instance isProbabilityMeasure_bvbsMeasure (α₁ β₁ α₂ β₂ ρ : ℝ) :
    IsProbabilityMeasure (bvbsMeasure α₁ β₁ α₂ β₂ ρ) := by rw [bvbsMeasure_def]; infer_instance

/-- Joint cumulative distribution function of the classical bivariate Birnbaum–Saunders
distribution on $(0, \infty)^2$ in square-root form. -/
theorem multivariateCdf_bvbsMeasure_of_pos {α₁ β₁ α₂ β₂ ρ : ℝ}
    {t : EuclideanSpace ℝ (Fin 2)} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂)
    (hβ₂ : 0 < β₂) (ht₀ : 0 < t 0) (ht₁ : 0 < t 1) :
    ProbabilityTheory.multivariateCdf (bvbsMeasure α₁ β₁ α₂ β₂ ρ) t =
      ProbabilityTheory.multivariateCdf (bivStdNormalMeasure ρ)
        (WithLp.toLp 2
          ![(Real.sqrt (t 0 / β₁) - Real.sqrt (β₁ / t 0)) / α₁,
            (Real.sqrt (t 1 / β₂) - Real.sqrt (β₂ / t 1)) / α₂]) := by
  rw [bvbsMeasure_def,
    multivariateCdf_bivNuBSMeasure_of_pos hα₁ hβ₁ one_half_pos hα₂ hβ₂ one_half_pos ht₀ ht₁]
  congr 1; ext i; fin_cases i <;>
    simp [bivNuBSTransform, nuBSTransform_def, Real.sqrt_eq_rpow]

/-- Classical bivariate Birnbaum–Saunders joint density formula on $(0, \infty)^2$ with factor
$1 / (8 \pi \alpha_1 \alpha_2 \beta_1 \beta_2 \sqrt{1 - \rho^2})$ and repaired $(t_1, t_2)$
cross-term. -/
theorem bvbsPDFReal_of_pos {α₁ β₁ α₂ β₂ ρ : ℝ} {t : EuclideanSpace ℝ (Fin 2)}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (ht₀ : 0 < t 0) (ht₁ : 0 < t 1) :
    bvbsPDFReal α₁ β₁ α₂ β₂ ρ t =
      (1 / (8 * Real.pi * α₁ * α₂ * β₁ * β₂ * Real.sqrt (1 - ρ ^ 2))) *
        ((β₁ / t 0) ^ ((1 : ℝ) / 2) + (β₁ / t 0) ^ ((3 : ℝ) / 2)) *
        ((β₂ / t 1) ^ ((1 : ℝ) / 2) + (β₂ / t 1) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
          ((1 / α₁ ^ 2) * (Real.sqrt (t 0 / β₁) - Real.sqrt (β₁ / t 0)) ^ 2 +
            (1 / α₂ ^ 2) * (Real.sqrt (t 1 / β₂) - Real.sqrt (β₂ / t 1)) ^ 2 -
            (2 * ρ / (α₁ * α₂)) * (Real.sqrt (t 0 / β₁) - Real.sqrt (β₁ / t 0)) *
              (Real.sqrt (t 1 / β₂) - Real.sqrt (β₂ / t 1)))) := by
  rw [bvbsPDFReal_def, bivNuBSPDFReal_of_pos ht₀ ht₁]
  have h1 : (t 0 / β₁) ^ ((1 : ℝ) / 2 - 1) = (β₁ / t 0) ^ ((1 : ℝ) / 2) := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (div_pos ht₀ hβ₁).le,
      ← Real.inv_rpow (div_pos ht₀ hβ₁).le, inv_div]
  have h2 : (t 1 / β₂) ^ ((1 : ℝ) / 2 - 1) = (β₂ / t 1) ^ ((1 : ℝ) / 2) := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (div_pos ht₁ hβ₂).le,
      ← Real.inv_rpow (div_pos ht₁ hβ₂).le, inv_div]
  rw [h1, h2, show (1 : ℝ) / 2 + 1 = 3 / 2 by ring]
  simp only [← Real.sqrt_eq_rpow]; ring

/-- Lebesgue density representation for the classical bivariate Birnbaum–Saunders measure. -/
theorem bvbsMeasure_eq_withDensity {α₁ β₁ α₂ β₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    bvbsMeasure α₁ β₁ α₂ β₂ ρ = volume.withDensity (bvbsPDF α₁ β₁ α₂ β₂ ρ) :=
  bivNuBSMeasure_eq_withDensity hα₁ hβ₁ one_half_pos hα₂ hβ₂ one_half_pos hρ₁ hρ₂

/-- Discrepancy witness for the repeated first-coordinate factor in the classical BVBS density
cross-term: at $(\alpha_1, \beta_1, \alpha_2, \beta_2, \rho) = (1, 1, 1, 1, 1/2)$ and
$(t_0, t_1) = (4, 1)$, the true density differs from the expression repeating
$(\sqrt{t_0 / \beta_1} - \sqrt{\beta_1 / t_0})$ twice in the cross-term. -/
theorem bvbsPDFReal_ne_repeated_first_coord_cross_term :
    let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
    bvbsPDFReal 1 1 1 1 (1 / 2) t ≠
      (1 / (8 * Real.pi * 1 * 1 * 1 * 1 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))) *
        ((1 / t 0) ^ ((1 : ℝ) / 2) + (1 / t 0) ^ ((3 : ℝ) / 2)) *
        ((1 / t 1) ^ ((1 : ℝ) / 2) + (1 / t 1) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(1 / (2 * (1 - (1 / 2 : ℝ) ^ 2))) *
          ((1 / 1 ^ 2) * (Real.sqrt (t 0 / 1) - Real.sqrt (1 / t 0)) ^ 2 +
            (1 / 1 ^ 2) * (Real.sqrt (t 1 / 1) - Real.sqrt (1 / t 1)) ^ 2 -
            (2 * (1 / 2 : ℝ) / (1 * 1)) * (Real.sqrt (t 0 / 1) - Real.sqrt (1 / t 0)) *
              (Real.sqrt (t 0 / 1) - Real.sqrt (1 / t 0)))) := by
  intro t
  have ht0 : t 0 = 4 := rfl
  have ht1 : t 1 = 1 := rfl
  rw [bvbsPDFReal_of_pos zero_lt_one zero_lt_one (by rw [ht0]; norm_num) (by rw [ht1]; norm_num),
    ht0, ht1]
  have hs4 : Real.sqrt (4 / 1) = 2 := by rw [div_one, sqrt_four_eq_two]
  have hs14 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, sqrt_four_eq_two]
  have hs1 : Real.sqrt (1 / 1) = 1 := by norm_num
  rw [hs4, hs14, hs1]
  have hc_pos : 0 < (1 / (8 * Real.pi * 1 * 1 * 1 * 1 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))) *
      (((1 : ℝ) / 4) ^ ((1 : ℝ) / 2) + ((1 : ℝ) / 4) ^ ((3 : ℝ) / 2)) *
      (((1 : ℝ) / 1) ^ ((1 : ℝ) / 2) + ((1 : ℝ) / 1) ^ ((3 : ℝ) / 2)) := by
    have hs : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  intro hEq
  have harg_eq := Real.exp_injective (mul_left_cancel₀ hc_pos.ne' hEq)
  norm_num at harg_eq

/-! ### 3. Marginal distributions and marginal integral identities -/

/-- First coordinate marginal of `bivNuBSMeasure` for $-1 \le \rho \le 1$ is
`nuBSMeasure α₁ β₁ ν₁`. -/
theorem map_fst_bivNuBSMeasure {ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1)
    (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) :
    (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).map (fun t ↦ t 0) = nuBSMeasure α₁ β₁ ν₁ := by
  have hm0 : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦ t 0 :=
    (PiLp.continuous_apply 2 _ 0).measurable
  rw [bivNuBSMeasure_def, Measure.map_map hm0 (measurable_bivNuBSInvTransform _ _ _ _ _ _)]
  have hcomp : (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 0) ∘
      bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂ =
      nuBSInvTransform α₁ β₁ ν₁ ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 := by ext z; simp
  rw [hcomp, ← Measure.map_map (measurable_nuBSInvTransform _ _ _) hm0,
    map_eval_bivStdNormalMeasure hρ₁ hρ₂ 0, ← nuBSMeasure_def]

/-- Second coordinate marginal of `bivNuBSMeasure` for $-1 \le \rho \le 1$ is
`nuBSMeasure α₂ β₂ ν₂`. -/
theorem map_snd_bivNuBSMeasure {ρ : ℝ} (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1)
    (α₁ β₁ ν₁ α₂ β₂ ν₂ : ℝ) :
    (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).map (fun t ↦ t 1) = nuBSMeasure α₂ β₂ ν₂ := by
  have hm1 : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1 :=
    (PiLp.continuous_apply 2 _ 1).measurable
  rw [bivNuBSMeasure_def, Measure.map_map hm1 (measurable_bivNuBSInvTransform _ _ _ _ _ _)]
  have hcomp : (fun t : EuclideanSpace ℝ (Fin 2) ↦ t 1) ∘
      bivNuBSInvTransform α₁ β₁ ν₁ α₂ β₂ ν₂ =
      nuBSInvTransform α₂ β₂ ν₂ ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 := by ext z; simp
  rw [hcomp, ← Measure.map_map (measurable_nuBSInvTransform _ _ _) hm1,
    map_eval_bivStdNormalMeasure hρ₁ hρ₂ 1, ← nuBSMeasure_def]

/-- Random-vector marginal theorem for the first coordinate: if $T$ has law
`bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ` with $-1 \le \rho \le 1$, then $T_0$ has law
`nuBSMeasure α₁ β₁ ν₁`. -/
theorem HasLaw.fst_bivNuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → EuclideanSpace ℝ (Fin 2)} {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1)
    (hT : HasLaw T (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) P) :
    HasLaw (fun ω ↦ T ω 0) (nuBSMeasure α₁ β₁ ν₁) P :=
  map_fst_bivNuBSMeasure hρ₁ hρ₂ α₁ β₁ ν₁ α₂ β₂ ν₂ ▸
    (hasLaw_map (PiLp.continuous_apply 2 _ 0).measurable.aemeasurable).comp hT

/-- Random-vector marginal theorem for the second coordinate: if $T$ has law
`bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ` with $-1 \le \rho \le 1$, then $T_1$ has law
`nuBSMeasure α₂ β₂ ν₂`. -/
theorem HasLaw.snd_bivNuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → EuclideanSpace ℝ (Fin 2)} {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1)
    (hT : HasLaw T (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) P) :
    HasLaw (fun ω ↦ T ω 1) (nuBSMeasure α₂ β₂ ν₂) P :=
  map_snd_bivNuBSMeasure hρ₁ hρ₂ α₁ β₁ ν₁ α₂ β₂ ν₂ ▸
    (hasLaw_map (PiLp.continuous_apply 2 _ 1).measurable.aemeasurable).comp hT

private lemma setIntegral_Ioi_gaussianPDFReal_comp_nuBSTransform {α β ν : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ t in Ioi (0 : ℝ),
        deriv (nuBSTransform α β ν) t * gaussianPDFReal μ v (nuBSTransform α β ν t) = 1 := by
  have himg : nuBSTransform α β ν '' Ioi (0 : ℝ) = Set.univ := by
    ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨nuBSInvTransform α β ν z, nuBSInvTransform_pos hβ z,
      nuBSTransform_nuBSInvTransform hα hβ hν z⟩⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht ↦ (hasDerivAt_nuBSTransform (α := α) (ν := ν) hβ
      ht).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (strictMonoOn_nuBSTransform hα hβ hν).injOn (gaussianPDFReal μ v)
  rw [himg, Measure.restrict_univ, integral_gaussianPDFReal_eq_one μ hv] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [abs_of_pos (deriv_nuBSTransform_pos hα hβ hν ht), smul_eq_mul]

/-- Integrating the joint density `bivNuBSPDFReal` over $t_2 \in (0, \infty)$ recovers the first
marginal density `nuBSPDFReal α₁ β₁ ν₁ t₁`. -/
theorem setIntegral_Ioi_snd_bivNuBSPDFReal {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (t₁ : ℝ) :
    ∫ t₂ in Ioi (0 : ℝ), bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (WithLp.toLp 2 ![t₁, t₂]) =
      nuBSPDFReal α₁ β₁ ν₁ t₁ := by
  by_cases ht₁ : 0 < t₁
  · have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
    have hv : (1 - ρ ^ 2).toNNReal ≠ 0 := by simp [Real.toNNReal_eq_zero, not_le.mpr h1]
    let u₁ := nuBSTransform α₁ β₁ ν₁ t₁
    have hcongr : EqOn (fun t₂ ↦ bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (WithLp.toLp 2 ![t₁, t₂]))
        (fun t₂ ↦ nuBSPDFReal α₁ β₁ ν₁ t₁ * (deriv (nuBSTransform α₂ β₂ ν₂) t₂ *
          gaussianPDFReal (ρ * u₁) (1 - ρ ^ 2).toNNReal (nuBSTransform α₂ β₂ ν₂ t₂))) (Ioi 0) :=
      fun t₂ ht₂ ↦ by
        dsimp only
        have hp0 : (WithLp.toLp 2 ![t₁, t₂] : EuclideanSpace ℝ (Fin 2)) 0 = t₁ := rfl
        have hp1 : (WithLp.toLp 2 ![t₁, t₂] : EuclideanSpace ℝ (Fin 2)) 1 = t₂ := rfl
        rw [bivNuBSPDFReal_eq_bivStdNormalPDFReal_mul_deriv hα₁ hβ₁ hα₂ hβ₂
          (hp0.symm ▸ ht₁) (hp1.symm ▸ ht₂), hp0, hp1,
          bivStdNormalPDFReal_eq_mul_condGaussianPDFReal hρ₁ hρ₂,
          nuBSPDFReal_eq_gaussianPDFReal_mul_deriv hα₁ hβ₁ ht₁,
          (hasDerivAt_nuBSTransform hβ₁ ht₁).deriv, (hasDerivAt_nuBSTransform hβ₂ ht₂).deriv]
        dsimp only [u₁]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      setIntegral_Ioi_gaussianPDFReal_comp_nuBSTransform hα₂ hβ₂ hν₂ (ρ * u₁) hv, mul_one]
  · rw [nuBSPDFReal_of_nonpos (not_lt.mp ht₁)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t₂ _ ↦
      bivNuBSPDFReal_of_not_pos fun h ↦ ht₁ h.1

/-- Integrating the joint density `bivNuBSPDFReal` over all $t_2 \in \mathbb{R}$ recovers the first
marginal density `nuBSPDFReal α₁ β₁ ν₁ t₁`. -/
theorem integral_snd_bivNuBSPDFReal {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (t₁ : ℝ) :
    ∫ t₂, bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (WithLp.toLp 2 ![t₁, t₂]) =
      nuBSPDFReal α₁ β₁ ν₁ t₁ := by
  have hind : (fun t₂ : ℝ ↦ bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (WithLp.toLp 2 ![t₁, t₂])) =
      (Ioi (0 : ℝ)).indicator
        (fun t₂ ↦ bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (WithLp.toLp 2 ![t₁, t₂])) := by
    ext t₂; by_cases ht₂ : 0 < t₂
    · rw [Set.indicator_of_mem (mem_Ioi.mpr ht₂)]
    · rw [Set.indicator_of_notMem (mem_Ioi.not.mpr ht₂)]
      exact bivNuBSPDFReal_of_not_pos fun h ↦ ht₂ h.2
  rw [hind, integral_indicator measurableSet_Ioi,
    setIntegral_Ioi_snd_bivNuBSPDFReal hα₁ hβ₁ hα₂ hβ₂ hν₂ hρ₁ hρ₂ t₁]

/-- Integrating the joint density `bivNuBSPDFReal` over $t_1 \in (0, \infty)$ recovers the second
marginal density `nuBSPDFReal α₂ β₂ ν₂ t₂`. -/
theorem setIntegral_Ioi_fst_bivNuBSPDFReal {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (t₂ : ℝ) :
    ∫ t₁ in Ioi (0 : ℝ), bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (WithLp.toLp 2 ![t₁, t₂]) =
      nuBSPDFReal α₂ β₂ ν₂ t₂ := by
  have hswap : ∀ t₁ : ℝ, bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (WithLp.toLp 2 ![t₁, t₂]) =
      bivNuBSPDFReal α₂ β₂ ν₂ α₁ β₁ ν₁ ρ (WithLp.toLp 2 ![t₂, t₁]) := fun t₁ ↦ by
    by_cases ht : 0 < t₁ ∧ 0 < t₂
    · have hp1 : (WithLp.toLp 2 ![t₁, t₂] : EuclideanSpace ℝ (Fin 2)) 0 = t₁ ∧
          (WithLp.toLp 2 ![t₁, t₂] : EuclideanSpace ℝ (Fin 2)) 1 = t₂ := ⟨rfl, rfl⟩
      have hp2 : (WithLp.toLp 2 ![t₂, t₁] : EuclideanSpace ℝ (Fin 2)) 0 = t₂ ∧
          (WithLp.toLp 2 ![t₂, t₁] : EuclideanSpace ℝ (Fin 2)) 1 = t₁ := ⟨rfl, rfl⟩
      rw [bivNuBSPDFReal_of_pos (hp1.1.symm ▸ ht.1) (hp1.2.symm ▸ ht.2),
        bivNuBSPDFReal_of_pos (hp2.1.symm ▸ ht.2) (hp2.2.symm ▸ ht.1),
        hp1.1, hp1.2, hp2.1, hp2.2]; ring_nf
    · rw [bivNuBSPDFReal_of_not_pos ht, bivNuBSPDFReal_of_not_pos (fun h ↦ ht ⟨h.2, h.1⟩)]
  simp_rw [hswap]
  exact setIntegral_Ioi_snd_bivNuBSPDFReal hα₂ hβ₂ hα₁ hβ₁ hν₁ hρ₁ hρ₂ t₂

/-- Integrating the joint density `bivNuBSPDFReal` over all $t_1 \in \mathbb{R}$ recovers the
second marginal density `nuBSPDFReal α₂ β₂ ν₂ t₂`. -/
theorem integral_fst_bivNuBSPDFReal {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (t₂ : ℝ) :
    ∫ t₁, bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (WithLp.toLp 2 ![t₁, t₂]) =
      nuBSPDFReal α₂ β₂ ν₂ t₂ := by
  have hind : (fun t₁ : ℝ ↦ bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (WithLp.toLp 2 ![t₁, t₂])) =
      (Ioi (0 : ℝ)).indicator
        (fun t₁ ↦ bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (WithLp.toLp 2 ![t₁, t₂])) := by
    ext t₁; by_cases ht₁ : 0 < t₁
    · rw [Set.indicator_of_mem (mem_Ioi.mpr ht₁)]
    · rw [Set.indicator_of_notMem (mem_Ioi.not.mpr ht₁)]
      exact bivNuBSPDFReal_of_not_pos fun h ↦ ht₁ h.1
  rw [hind, integral_indicator measurableSet_Ioi,
    setIntegral_Ioi_fst_bivNuBSPDFReal hα₁ hβ₁ hν₁ hα₂ hβ₂ hρ₁ hρ₂ t₂]

/-! ### 4. Coordinatewise reciprocal transformations and correlation-sign errata -/

/-- Simultaneous reciprocal transformation $(t_0, t_1) \mapsto (t_0^{-1}, t_1^{-1})$ maps
`bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ` to `bivNuBSMeasure α₁ β₁⁻¹ ν₁ α₂ β₂⁻¹ ν₂ ρ`. -/
@[simp]
theorem map_inv_both_bivNuBSMeasure (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) :
    (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).map (fun t ↦ WithLp.toLp 2 ![(t 0)⁻¹, (t 1)⁻¹]) =
      bivNuBSMeasure α₁ β₁⁻¹ ν₁ α₂ β₂⁻¹ ν₂ ρ := by
  have hmeas : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![(t 0)⁻¹, (t 1)⁻¹] := measurable_toLp_fin2 (by fun_prop) (by fun_prop)
  rw [bivNuBSMeasure_def, bivNuBSMeasure_def,
    Measure.map_map hmeas (measurable_bivNuBSInvTransform _ _ _ _ _ _)]
  conv_rhs => rw [← map_neg_bivStdNormalMeasure ρ,
    Measure.map_map (measurable_bivNuBSInvTransform _ _ _ _ _ _) (by fun_prop)]
  congr 1; ext z i; fin_cases i <;> simp

/-- Random-vector simultaneous reciprocal transformation: $(T_0^{-1}, T_1^{-1})$ has law
`bivNuBSMeasure α₁ β₁⁻¹ ν₁ α₂ β₂⁻¹ ν₂ ρ`. -/
theorem HasLaw.inv_both_bivNuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → EuclideanSpace ℝ (Fin 2)} {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hT : HasLaw T (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ![(T ω 0)⁻¹, (T ω 1)⁻¹])
      (bivNuBSMeasure α₁ β₁⁻¹ ν₁ α₂ β₂⁻¹ ν₂ ρ) P := by
  have hm : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![(t 0)⁻¹, (t 1)⁻¹] :=
    measurable_toLp_fin2 (by fun_prop) (by fun_prop)
  exact map_inv_both_bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ ▸ (hasLaw_map hm.aemeasurable).comp hT

/-- Repaired first-coordinate reciprocal transformation $(t_0, t_1) \mapsto (t_0^{-1}, t_1)$: maps
`bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ` to `bivNuBSMeasure α₁ β₁⁻¹ ν₁ α₂ β₂ ν₂ (-ρ)`. -/
@[simp]
theorem map_inv_fst_bivNuBSMeasure (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) :
    (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).map (fun t ↦ WithLp.toLp 2 ![(t 0)⁻¹, t 1]) =
      bivNuBSMeasure α₁ β₁⁻¹ ν₁ α₂ β₂ ν₂ (-ρ) := by
  have hmeas : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![(t 0)⁻¹, t 1] := measurable_toLp_fin2 (by fun_prop) (by fun_prop)
  have hmeas_refl : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![-(z 0), z 1] := measurable_toLp_fin2 (by fun_prop) (by fun_prop)
  rw [bivNuBSMeasure_def, bivNuBSMeasure_def,
    Measure.map_map hmeas (measurable_bivNuBSInvTransform _ _ _ _ _ _),
    ← map_neg_fst_bivStdNormalMeasure ρ,
    Measure.map_map (measurable_bivNuBSInvTransform _ _ _ _ _ _) hmeas_refl]
  congr 1; ext z i; fin_cases i <;> simp

/-- Random-vector first-coordinate reciprocal transformation: $(T_0^{-1}, T_1)$ has law
`bivNuBSMeasure α₁ β₁⁻¹ ν₁ α₂ β₂ ν₂ (-ρ)`. -/
theorem HasLaw.inv_fst_bivNuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → EuclideanSpace ℝ (Fin 2)} {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hT : HasLaw T (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ![(T ω 0)⁻¹, T ω 1])
      (bivNuBSMeasure α₁ β₁⁻¹ ν₁ α₂ β₂ ν₂ (-ρ)) P := by
  have hm : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![(t 0)⁻¹, t 1] :=
    measurable_toLp_fin2 (by fun_prop) (by fun_prop)
  exact map_inv_fst_bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ ▸ (hasLaw_map hm.aemeasurable).comp hT

/-- Repaired second-coordinate reciprocal transformation $(t_0, t_1) \mapsto (t_0, t_1^{-1})$: maps
`bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ` to `bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂⁻¹ ν₂ (-ρ)`. -/
@[simp]
theorem map_inv_snd_bivNuBSMeasure (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) :
    (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).map (fun t ↦ WithLp.toLp 2 ![t 0, (t 1)⁻¹]) =
      bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂⁻¹ ν₂ (-ρ) := by
  have hmeas : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![t 0, (t 1)⁻¹] := measurable_toLp_fin2 (by fun_prop) (by fun_prop)
  have hmeas_refl : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![z 0, -(z 1)] := measurable_toLp_fin2 (by fun_prop) (by fun_prop)
  rw [bivNuBSMeasure_def, bivNuBSMeasure_def,
    Measure.map_map hmeas (measurable_bivNuBSInvTransform _ _ _ _ _ _),
    ← map_neg_snd_bivStdNormalMeasure ρ,
    Measure.map_map (measurable_bivNuBSInvTransform _ _ _ _ _ _) hmeas_refl]
  congr 1; ext z i; fin_cases i <;> simp

/-- Random-vector second-coordinate reciprocal transformation: $(T_0, T_1^{-1})$ has law
`bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂⁻¹ ν₂ (-ρ)`. -/
theorem HasLaw.inv_snd_bivNuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → EuclideanSpace ℝ (Fin 2)} {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hT : HasLaw T (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 ![T ω 0, (T ω 1)⁻¹])
      (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂⁻¹ ν₂ (-ρ)) P := by
  have hm : Measurable fun t : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![t 0, (t 1)⁻¹] :=
    measurable_toLp_fin2 (by fun_prop) (by fun_prop)
  exact map_inv_snd_bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ ▸ (hasLaw_map hm.aemeasurable).comp hT

/-- Sharp characterization of when the unnegated correlation parameter $+\rho$ holds under
first-coordinate inversion: for $\alpha_i, \beta_i, \nu_i > 0$ and $-1 \le \rho \le 1$, the
pushforward under $(t_0, t_1) \mapsto (t_0^{-1}, t_1)$ equals
`bivNuBSMeasure α₁ β₁⁻¹ ν₁ α₂ β₂ ν₂ ρ` if and only if $\rho = 0$. -/
theorem map_inv_fst_bivNuBSMeasure_eq_same_corr_iff {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).map (fun t ↦ WithLp.toLp 2 ![(t 0)⁻¹, t 1]) =
      bivNuBSMeasure α₁ β₁⁻¹ ν₁ α₂ β₂ ν₂ ρ ↔ ρ = 0 := by
  rw [map_inv_fst_bivNuBSMeasure]
  refine ⟨fun hEq ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hmap := congrArg (fun μ ↦ μ.map (bivNuBSTransform α₁ β₁⁻¹ ν₁ α₂ β₂ ν₂)) hEq
  simp only [map_bivNuBSTransform_bivNuBSMeasure hα₁ (inv_pos.mpr hβ₁) hν₁ hα₂ hβ₂ hν₂] at hmap
  have hcov := congrArg (fun μ ↦ cov[fun z ↦ z 0, fun z ↦ z 1; μ]) hmap
  rw [covariance_eval_bivStdNormalMeasure (by linarith) (by linarith),
    covariance_eval_bivStdNormalMeasure hρ₁ hρ₂] at hcov
  linarith

/-- Sharp characterization of when the unnegated correlation parameter $+\rho$ holds under
second-coordinate inversion: for $\alpha_i, \beta_i, \nu_i > 0$ and $-1 \le \rho \le 1$, the
pushforward under $(t_0, t_1) \mapsto (t_0, t_1^{-1})$ equals
`bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂⁻¹ ν₂ ρ` if and only if $\rho = 0$. -/
theorem map_inv_snd_bivNuBSMeasure_eq_same_corr_iff {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (hρ₁ : -1 ≤ ρ) (hρ₂ : ρ ≤ 1) :
    (bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂ ν₂ ρ).map (fun t ↦ WithLp.toLp 2 ![t 0, (t 1)⁻¹]) =
      bivNuBSMeasure α₁ β₁ ν₁ α₂ β₂⁻¹ ν₂ ρ ↔ ρ = 0 := by
  rw [map_inv_snd_bivNuBSMeasure]
  refine ⟨fun hEq ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hmap := congrArg (fun μ ↦ μ.map (bivNuBSTransform α₁ β₁ ν₁ α₂ β₂⁻¹ ν₂)) hEq
  simp only [map_bivNuBSTransform_bivNuBSMeasure hα₁ hβ₁ hν₁ hα₂ (inv_pos.mpr hβ₂) hν₂] at hmap
  have hcov := congrArg (fun μ ↦ cov[fun z ↦ z 0, fun z ↦ z 1; μ]) hmap
  rw [covariance_eval_bivStdNormalMeasure (by linarith) (by linarith),
    covariance_eval_bivStdNormalMeasure hρ₁ hρ₂] at hcov
  linarith

/-- Concrete counterexample to preserving correlation $+\rho$ under $(t_0, t_1) \mapsto
(t_0^{-1}, t_1)$ at $(\alpha_1, \beta_1, \nu_1, \alpha_2, \beta_2, \nu_2, \rho) =
(1, 1, 1/2, 1, 1, 1/2, 1/2)$. -/
theorem map_inv_fst_bivNuBSMeasure_ne_same_corr :
    (bivNuBSMeasure 1 1 (1 / 2) 1 1 (1 / 2) (1 / 2)).map
      (fun t ↦ WithLp.toLp 2 ![(t 0)⁻¹, t 1]) ≠
      bivNuBSMeasure 1 (1 : ℝ)⁻¹ (1 / 2) 1 1 (1 / 2) (1 / 2) := fun h ↦
  absurd ((map_inv_fst_bivNuBSMeasure_eq_same_corr_iff zero_lt_one zero_lt_one one_half_pos
    zero_lt_one zero_lt_one one_half_pos (by norm_num) (by norm_num)).mp h) (by norm_num)

/-- Concrete counterexample to preserving correlation $+\rho$ under $(t_0, t_1) \mapsto
(t_0, t_1^{-1})$ at $(\alpha_1, \beta_1, \nu_1, \alpha_2, \beta_2, \nu_2, \rho) =
(1, 1, 1/2, 1, 1, 1/2, 1/2)$. -/
theorem map_inv_snd_bivNuBSMeasure_ne_same_corr :
    (bivNuBSMeasure 1 1 (1 / 2) 1 1 (1 / 2) (1 / 2)).map
      (fun t ↦ WithLp.toLp 2 ![t 0, (t 1)⁻¹]) ≠
      bivNuBSMeasure 1 1 (1 / 2) 1 (1 : ℝ)⁻¹ (1 / 2) (1 / 2) := fun h ↦
  absurd ((map_inv_snd_bivNuBSMeasure_eq_same_corr_iff zero_lt_one zero_lt_one one_half_pos
    zero_lt_one zero_lt_one one_half_pos (by norm_num) (by norm_num)).mp h) (by norm_num)

/-! ### 5. Bivariate sample likelihood and log-likelihood functions -/

/-- Sample likelihood function $L(\theta) = \prod_{i=1}^n f_{T_1, T_2}(t_{1i}, t_{2i}; \theta)$ for
an $n$-observation bivariate sample `t : Fin n → EuclideanSpace ℝ (Fin 2)`. -/
def bivNuBSLikelihood (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin 2))
    (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) : ℝ :=
  ∏ i, bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (t i)

/-- Definitional expansion of `bivNuBSLikelihood`. -/
theorem bivNuBSLikelihood_def (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin 2))
    (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) :
    bivNuBSLikelihood n t α₁ β₁ ν₁ α₂ β₂ ν₂ ρ =
      ∏ i, bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (t i) := by rfl

/-- Expanded product-exponential form of `bivNuBSLikelihood` for positive bivariate observations
$t_{i,0} > 0 \wedge t_{i,1} > 0$. -/
theorem bivNuBSLikelihood_eq_of_pos {n : ℕ} {t : Fin n → EuclideanSpace ℝ (Fin 2)}
    (ht : ∀ i, 0 < t i 0 ∧ 0 < t i 1) (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) :
    bivNuBSLikelihood n t α₁ β₁ ν₁ α₂ β₂ ν₂ ρ =
      (ν₁ * ν₂ / (2 * Real.pi * α₁ * α₂ * β₁ * β₂ * Real.sqrt (1 - ρ ^ 2))) ^ n *
        (∏ i, ((t i 0 / β₁) ^ (ν₁ - 1) + (β₁ / t i 0) ^ (ν₁ + 1)) *
          ((t i 1 / β₂) ^ (ν₂ - 1) + (β₂ / t i 1) ^ (ν₂ + 1))) *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) * ∑ i,
          ((1 / α₁ ^ 2) * ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) ^ 2 +
            (1 / α₂ ^ 2) * ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂) ^ 2 -
            (2 * ρ / (α₁ * α₂)) * ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) *
              ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂))) := by
  rw [bivNuBSLikelihood_def]
  have hterm : ∀ i, bivNuBSPDFReal α₁ β₁ ν₁ α₂ β₂ ν₂ ρ (t i) =
      (ν₁ * ν₂ / (2 * Real.pi * α₁ * α₂ * β₁ * β₂ * Real.sqrt (1 - ρ ^ 2))) *
        (((t i 0 / β₁) ^ (ν₁ - 1) + (β₁ / t i 0) ^ (ν₁ + 1)) *
          ((t i 1 / β₂) ^ (ν₂ - 1) + (β₂ / t i 1) ^ (ν₂ + 1))) *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
          ((1 / α₁ ^ 2) * ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) ^ 2 +
            (1 / α₂ ^ 2) * ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂) ^ 2 -
            (2 * ρ / (α₁ * α₂)) * ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) *
              ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂))) := fun i ↦ by
    rw [bivNuBSPDFReal_of_pos (ht i).1 (ht i).2]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum]

/-- Discrepancy witness for omitting the $\nu_1, \nu_2$ exponents on $(\beta_1 / t_{1i})$ and
$(\beta_2 / t_{2i})$ in the likelihood cross-term: at $n = 1$, $t_0 = (4, 4)$,
$(\alpha_1, \beta_1, \nu_1, \alpha_2, \beta_2, \nu_2, \rho) = (1, 1, 1/2, 1, 1, 1/2, 1/2)$, the
unexponentiated cross-term expression differs from `bivNuBSLikelihood`. -/
theorem bivNuBSLikelihood_ne_unexponentiated_cross_term :
    let t : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![4, 4]
    bivNuBSLikelihood 1 t 1 1 (1 / 2) 1 1 (1 / 2) (1 / 2) ≠
      ((1 / 2 : ℝ) * (1 / 2) /
        (2 * Real.pi * 1 * 1 * 1 * 1 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))) ^ 1 *
        (∏ i : Fin 1, ((t i 0 / 1) ^ ((1 : ℝ) / 2 - 1) + (1 / t i 0) ^ ((1 : ℝ) / 2 + 1)) *
          ((t i 1 / 1) ^ ((1 : ℝ) / 2 - 1) + (1 / t i 1) ^ ((1 : ℝ) / 2 + 1))) *
        Real.exp (-(1 / (2 * (1 - (1 / 2 : ℝ) ^ 2))) * ∑ i : Fin 1,
          ((1 / 1 ^ 2) * ((t i 0 / 1) ^ ((1 : ℝ) / 2) - (1 / t i 0) ^ ((1 : ℝ) / 2)) ^ 2 +
            (1 / 1 ^ 2) * ((t i 1 / 1) ^ ((1 : ℝ) / 2) - (1 / t i 1) ^ ((1 : ℝ) / 2)) ^ 2 -
            (2 * (1 / 2 : ℝ) / (1 * 1)) * ((t i 0 / 1) ^ ((1 : ℝ) / 2) - (1 / t i 0)) *
              ((t i 1 / 1) ^ ((1 : ℝ) / 2) - (1 / t i 1)))) := by
  intro t
  have ht : ∀ i : Fin 1, 0 < t i 0 ∧ 0 < t i 1 := fun _ ↦ by
    change (0 : ℝ) < 4 ∧ (0 : ℝ) < 4; norm_num
  rw [bivNuBSLikelihood_eq_of_pos ht]
  have ht0 : t 0 0 = 4 := rfl
  have ht1 : t 0 1 = 4 := rfl
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, pow_one, ht0, ht1]
  have hr4 : (4 / 1 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [div_one, ← Real.sqrt_eq_rpow, sqrt_four_eq_two]
  have hr14 : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, sqrt_four_eq_two]
  have hc_pos : 0 < ((1 / 2 : ℝ) * (1 / 2) /
      (2 * Real.pi * 1 * 1 * 1 * 1 * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))) *
      (((4 / 1 : ℝ) ^ ((1 : ℝ) / 2 - 1) + (1 / 4 : ℝ) ^ ((1 : ℝ) / 2 + 1)) *
        ((4 / 1 : ℝ) ^ ((1 : ℝ) / 2 - 1) + (1 / 4 : ℝ) ^ ((1 : ℝ) / 2 + 1))) := by
    have hs : 0 < Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  intro hEq
  have harg_eq := Real.exp_injective (mul_left_cancel₀ hc_pos.ne' hEq)
  rw [hr4, hr14] at harg_eq
  norm_num at harg_eq

/-- Sample log-likelihood function $\ell(\alpha_1, \beta_1, \nu_1, \alpha_2, \beta_2, \nu_2, \rho)$
for an $n$-observation bivariate sample `t : Fin n → EuclideanSpace ℝ (Fin 2)`. -/
def bivNuBSLogLikelihood (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin 2))
    (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) : ℝ :=
  (n : ℝ) * Real.log ν₁ + (n : ℝ) * Real.log ν₂ - (n : ℝ) * Real.log α₁ - (n : ℝ) * Real.log α₂ -
    (n : ℝ) * Real.log β₁ - (n : ℝ) * Real.log β₂ - (n : ℝ) * Real.log (2 * Real.pi) -
    ((n : ℝ) / 2) * Real.log (1 - ρ ^ 2) +
    (∑ i, Real.log ((t i 0 / β₁) ^ (ν₁ - 1) + (β₁ / t i 0) ^ (ν₁ + 1))) +
    (∑ i, Real.log ((t i 1 / β₂) ^ (ν₂ - 1) + (β₂ / t i 1) ^ (ν₂ + 1))) -
    (1 / (2 * (1 - ρ ^ 2))) *
      ((∑ i, (1 / α₁ ^ 2) * ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) ^ 2) +
        (∑ i, (1 / α₂ ^ 2) * ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂) ^ 2) -
        (2 * ρ / (α₁ * α₂)) * ∑ i, ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) *
          ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂))

/-- Definitional expansion of `bivNuBSLogLikelihood`. -/
theorem bivNuBSLogLikelihood_def (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin 2))
    (α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ) :
    bivNuBSLogLikelihood n t α₁ β₁ ν₁ α₂ β₂ ν₂ ρ =
      (n : ℝ) * Real.log ν₁ + (n : ℝ) * Real.log ν₂ - (n : ℝ) * Real.log α₁ -
        (n : ℝ) * Real.log α₂ - (n : ℝ) * Real.log β₁ - (n : ℝ) * Real.log β₂ -
        (n : ℝ) * Real.log (2 * Real.pi) - ((n : ℝ) / 2) * Real.log (1 - ρ ^ 2) +
        (∑ i, Real.log ((t i 0 / β₁) ^ (ν₁ - 1) + (β₁ / t i 0) ^ (ν₁ + 1))) +
        (∑ i, Real.log ((t i 1 / β₂) ^ (ν₂ - 1) + (β₂ / t i 1) ^ (ν₂ + 1))) -
        (1 / (2 * (1 - ρ ^ 2))) *
          ((∑ i, (1 / α₁ ^ 2) * ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) ^ 2) +
            (∑ i, (1 / α₂ ^ 2) * ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂) ^ 2) -
            (2 * ρ / (α₁ * α₂)) * ∑ i, ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) *
              ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂)) := by rfl

/-- Exact agreement `Real.log (bivNuBSLikelihood ...) = bivNuBSLogLikelihood ...` for
$\alpha_i, \beta_i, \nu_i > 0$, $-1 < \rho < 1$, and positive bivariate sample points
$t_{i,0}, t_{i,1} > 0$. -/
theorem log_bivNuBSLikelihood_eq {n : ℕ} {t : Fin n → EuclideanSpace ℝ (Fin 2)}
    {α₁ β₁ ν₁ α₂ β₂ ν₂ ρ : ℝ}
    (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hν₁ : 0 < ν₁)
    (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hν₂ : 0 < ν₂) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (ht : ∀ i, 0 < t i 0 ∧ 0 < t i 1) :
    Real.log (bivNuBSLikelihood n t α₁ β₁ ν₁ α₂ β₂ ν₂ ρ) =
      bivNuBSLogLikelihood n t α₁ β₁ ν₁ α₂ β₂ ν₂ ρ := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hs_pos : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1
  have hden_pos : 0 < 2 * Real.pi * α₁ * α₂ * β₁ * β₂ * Real.sqrt (1 - ρ ^ 2) := by positivity
  have hc_pos : 0 < ν₁ * ν₂ / (2 * Real.pi * α₁ * α₂ * β₁ * β₂ * Real.sqrt (1 - ρ ^ 2)) :=
    div_pos (mul_pos hν₁ hν₂) hden_pos
  have hj1_pos : ∀ i, 0 < (t i 0 / β₁) ^ (ν₁ - 1) + (β₁ / t i 0) ^ (ν₁ + 1) := fun i ↦
    add_pos (Real.rpow_pos_of_pos (div_pos (ht i).1 hβ₁) _)
      (Real.rpow_pos_of_pos (div_pos hβ₁ (ht i).1) _)
  have hj2_pos : ∀ i, 0 < (t i 1 / β₂) ^ (ν₂ - 1) + (β₂ / t i 1) ^ (ν₂ + 1) := fun i ↦
    add_pos (Real.rpow_pos_of_pos (div_pos (ht i).2 hβ₂) _)
      (Real.rpow_pos_of_pos (div_pos hβ₂ (ht i).2) _)
  have hp_pos : 0 < ∏ i, ((t i 0 / β₁) ^ (ν₁ - 1) + (β₁ / t i 0) ^ (ν₁ + 1)) *
      ((t i 1 / β₂) ^ (ν₂ - 1) + (β₂ / t i 1) ^ (ν₂ + 1)) :=
    Finset.prod_pos fun i _ ↦ mul_pos (hj1_pos i) (hj2_pos i)
  rw [bivNuBSLikelihood_eq_of_pos ht,
    Real.log_mul (mul_pos (pow_pos hc_pos n) hp_pos).ne' (Real.exp_pos _).ne',
    Real.log_mul (pow_pos hc_pos n).ne' hp_pos.ne', Real.log_pow, Real.log_exp,
    Real.log_prod (fun i _ ↦ (mul_pos (hj1_pos i) (hj2_pos i)).ne'),
    Real.log_div (mul_pos hν₁ hν₂).ne' hden_pos.ne', Real.log_mul hν₁.ne' hν₂.ne',
    Real.log_mul (by positivity) hs_pos.ne', Real.log_mul (by positivity) hβ₂.ne',
    Real.log_mul (by positivity) hβ₁.ne', Real.log_mul (by positivity) hα₂.ne',
    Real.log_mul Real.two_pi_pos.ne' hα₁.ne', Real.log_sqrt h1.le, bivNuBSLogLikelihood_def]
  have hsum_log : ∑ i, Real.log (((t i 0 / β₁) ^ (ν₁ - 1) + (β₁ / t i 0) ^ (ν₁ + 1)) *
      ((t i 1 / β₂) ^ (ν₂ - 1) + (β₂ / t i 1) ^ (ν₂ + 1))) =
      (∑ i, Real.log ((t i 0 / β₁) ^ (ν₁ - 1) + (β₁ / t i 0) ^ (ν₁ + 1))) +
        ∑ i, Real.log ((t i 1 / β₂) ^ (ν₂ - 1) + (β₂ / t i 1) ^ (ν₂ + 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Real.log_mul (hj1_pos i).ne' (hj2_pos i).ne'
  have hsum_quad : ∑ i, ((1 / α₁ ^ 2) * ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) ^ 2 +
      (1 / α₂ ^ 2) * ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂) ^ 2 -
      (2 * ρ / (α₁ * α₂)) * ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) *
        ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂)) =
      (∑ i, (1 / α₁ ^ 2) * ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) ^ 2) +
        (∑ i, (1 / α₂ ^ 2) * ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂) ^ 2) -
        (2 * ρ / (α₁ * α₂)) * ∑ i, ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) *
          ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂) := by
    simp_rw [mul_assoc (2 * ρ / (α₁ * α₂))]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum_log, hsum_quad]; ring

private lemma sq_rpow_sub_inv_rpow {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    (u ^ ν - u⁻¹ ^ ν) ^ 2 = u ^ (2 * ν) + u⁻¹ ^ (2 * ν) - 2 := by
  have hprod : u ^ ν * u⁻¹ ^ ν = 1 := by
    rw [← Real.mul_rpow hu.le (inv_pos.mpr hu).le, mul_inv_cancel₀ hu.ne', Real.one_rpow]
  have hsq1 : (u ^ ν) ^ 2 = u ^ (2 * ν) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le, Nat.cast_ofNat, mul_comm]
  have hsq2 : (u⁻¹ ^ ν) ^ 2 = u⁻¹ ^ (2 * ν) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (inv_pos.mpr hu).le, Nat.cast_ofNat, mul_comm]
  calc (u ^ ν - u⁻¹ ^ ν) ^ 2 = (u ^ ν) ^ 2 + (u⁻¹ ^ ν) ^ 2 - 2 * (u ^ ν * u⁻¹ ^ ν) := by ring
    _ = u ^ (2 * ν) + u⁻¹ ^ (2 * ν) - 2 := by rw [hsq1, hsq2, hprod, mul_one]

/-- At zero correlation $\rho = 0$, `bivNuBSLogLikelihood` splits into the sum of the two marginal
univariate log-likelihoods `nuBSLogLikelihood`. -/
theorem bivNuBSLogLikelihood_zero_corr {n : ℕ} {t : Fin n → EuclideanSpace ℝ (Fin 2)}
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (ht : ∀ i, 0 < t i 0 ∧ 0 < t i 1)
    (α₁ ν₁ α₂ ν₂ : ℝ) :
    bivNuBSLogLikelihood n t α₁ β₁ ν₁ α₂ β₂ ν₂ 0 =
      nuBSLogLikelihood n (fun i ↦ t i 0) α₁ β₁ ν₁ +
        nuBSLogLikelihood n (fun i ↦ t i 1) α₂ β₂ ν₂ := by
  rw [bivNuBSLogLikelihood_def, nuBSLogLikelihood_def, nuBSLogLikelihood_def]
  have hq1 : ∑ i, (1 / α₁ ^ 2) * ((t i 0 / β₁) ^ ν₁ - (β₁ / t i 0) ^ ν₁) ^ 2 =
      (1 / α₁ ^ 2) * ∑ i, ((t i 0 / β₁) ^ (2 * ν₁) + (β₁ / t i 0) ^ (2 * ν₁) - 2) := by
    rw [← Finset.mul_sum]; refine congrArg ((1 / α₁ ^ 2) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [show β₁ / t i 0 = (t i 0 / β₁)⁻¹ from (inv_div (t i 0) β₁).symm,
      sq_rpow_sub_inv_rpow (div_pos (ht i).1 hβ₁)]
  have hq2 : ∑ i, (1 / α₂ ^ 2) * ((t i 1 / β₂) ^ ν₂ - (β₂ / t i 1) ^ ν₂) ^ 2 =
      (1 / α₂ ^ 2) * ∑ i, ((t i 1 / β₂) ^ (2 * ν₂) + (β₂ / t i 1) ^ (2 * ν₂) - 2) := by
    rw [← Finset.mul_sum]; refine congrArg ((1 / α₂ ^ 2) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [show β₂ / t i 1 = (t i 1 / β₂)⁻¹ from (inv_div (t i 1) β₂).symm,
      sq_rpow_sub_inv_rpow (div_pos (ht i).2 hβ₂)]
  rw [hq1, hq2]
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.log_one, mul_zero, zero_div]; ring

/-- Counterexample to the denominator brace-grouping expression in the log-likelihood: at $n = 1$,
$t_0 = (1, 4)$, $(\alpha_1, \beta_1, \nu_1, \alpha_2, \beta_2, \nu_2, \rho) =
(1, 1, 1/2, 1, 1, 1/2, 0)$, placing $((t_{2i} / \beta_2)^{\nu_2} - (\beta_2 / t_{2i})^{\nu_2})^2$
in the denominator of $1 / \alpha_2^2$ does not equal `Real.log (bivNuBSLikelihood ...)`. -/
theorem log_bivNuBSLikelihood_ne_denom_sq_typo :
    let t : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 4]
    Real.log (bivNuBSLikelihood 1 t 1 1 (1 / 2) 1 1 (1 / 2) 0) ≠
      (1 : ℝ) * Real.log (1 / 2) + (1 : ℝ) * Real.log (1 / 2) - (1 : ℝ) * Real.log 1 -
        (1 : ℝ) * Real.log 1 - (1 : ℝ) * Real.log 1 - (1 : ℝ) * Real.log 1 -
        (1 : ℝ) * Real.log (2 * Real.pi) - ((1 : ℝ) / 2) * Real.log (1 - (0 : ℝ) ^ 2) +
        (∑ i : Fin 1, Real.log ((t i 0 / 1) ^ ((1 : ℝ) / 2 - 1) +
          (1 / t i 0) ^ ((1 : ℝ) / 2 + 1))) +
        (∑ i : Fin 1, Real.log ((t i 1 / 1) ^ ((1 : ℝ) / 2 - 1) +
          (1 / t i 1) ^ ((1 : ℝ) / 2 + 1))) -
        (1 / (2 * (1 - (0 : ℝ) ^ 2))) *
          ((∑ i : Fin 1, (1 / 1 ^ 2) *
              ((t i 0 / 1) ^ ((1 : ℝ) / 2) - (1 / t i 0) ^ ((1 : ℝ) / 2)) ^ 2) +
            (∑ i : Fin 1, 1 / (1 ^ 2 *
              ((t i 1 / 1) ^ ((1 : ℝ) / 2) - (1 / t i 1) ^ ((1 : ℝ) / 2)) ^ 2)) -
            (2 * (0 : ℝ) / (1 * 1)) * ∑ i : Fin 1,
              ((t i 0 / 1) ^ ((1 : ℝ) / 2) - (1 / t i 0) ^ ((1 : ℝ) / 2)) *
                ((t i 1 / 1) ^ ((1 : ℝ) / 2) - (1 / t i 1) ^ ((1 : ℝ) / 2))) := by
  intro t
  have ht : ∀ i : Fin 1, 0 < t i 0 ∧ 0 < t i 1 := fun _ ↦ by
    change (0 : ℝ) < 1 ∧ (0 : ℝ) < 4; norm_num
  rw [log_bivNuBSLikelihood_eq zero_lt_one zero_lt_one one_half_pos zero_lt_one zero_lt_one
    one_half_pos (by norm_num) (by norm_num) ht, bivNuBSLogLikelihood_def]
  have ht0 : t 0 0 = 1 := rfl
  have ht1 : t 0 1 = 4 := rfl
  simp only [Fin.sum_univ_one, Nat.cast_one, ht0, ht1]
  have hr4 : (4 / 1 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    rw [div_one, ← Real.sqrt_eq_rpow, sqrt_four_eq_two]
  have hr14 : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, sqrt_four_eq_two]
  intro hEq; rw [hr4, hr14] at hEq; norm_num at hEq

end Papers.arxiv_2109_00880
