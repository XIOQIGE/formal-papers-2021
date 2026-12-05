module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao,
"Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter",
arXiv:2104.04376 (v1), https://arxiv.org/abs/2104.04376.
Original paper copyright (c) 2021 Stefan Bilbao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_04376.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Nonlinear Moog VCF: Scaled Factorization and Lyapunov Function (`arXiv:2104.04376v1`)

This module formalizes the first half of Section 3 of Stefan Bilbao, *Lyapunov Function for the
Nonlinear Moog Voltage Controlled Filter* (`arXiv:2104.04376v1`), establishing the diagonal state
scaling `w = D x`, the scaled nonlinearity vector `z(w)`, the continuous gain quotient `g(w_4)` and
its range bounds, the ODE factorization `\dot{w} = \omega_0 Q(d, g(w_4)) z(w)`, and the
logarithmic-cosine Lyapunov function `V(w)` with properties `(C1)`, `(C2)`, `(C4)`, exact gradient
`\nabla_w V = z`, and time derivative `\dot{V} = \omega_0 z^T Q_s z`.

## Main declarations

- **Diagonal scaling and ODE factorization (`\eqref{zdef}`, `\eqref{gdef}`)**:
  `Papers.arxiv_2104_04376.nlScaleMatrix`, `Papers.arxiv_2104_04376.nlZVec`,
  `Papers.arxiv_2104_04376.nlG`, `Papers.arxiv_2104_04376.nlQMatrix`,
  `Papers.arxiv_2104_04376.nlQSymmMatrix`, `Papers.arxiv_2104_04376.nlZVec_eq_zero_iff`,
  `Papers.arxiv_2104_04376.nlG_of_ne_zero`, `Papers.arxiv_2104_04376.tendsto_nlG_zero`,
  `Papers.arxiv_2104_04376.continuous_nlG`, `Papers.arxiv_2104_04376.nlG_bounds_of_le_one`,
  `Papers.arxiv_2104_04376.nlG_bounds_of_one_le`,
  `Papers.arxiv_2104_04376.nlG_strict_gt_one_of_one_lt_of_ne_zero`,
  `Papers.arxiv_2104_04376.nlScaleMatrix_toEuclideanLin_moogVCFOfAlpha`,
  `Papers.arxiv_2104_04376.hasDerivAt_nlScaleMatrix_comp`.
- **Lyapunov function (`\eqref{Lyapunov_def}`) and gradient/derivative**:
  `Papers.arxiv_2104_04376.moogLyapunovW`, `Papers.arxiv_2104_04376.moogLyapunov`,
  `Papers.arxiv_2104_04376.moogLyapunov_eq`,
  `Papers.arxiv_2104_04376.contDiff_moogLyapunovW`,
  `Papers.arxiv_2104_04376.contDiff_moogLyapunov`,
  `Papers.arxiv_2104_04376.moogLyapunovW_isLyapunovC1`,
  `Papers.arxiv_2104_04376.moogLyapunovW_isLyapunovC2`,
  `Papers.arxiv_2104_04376.moogLyapunovW_isLyapunovC4`,
  `Papers.arxiv_2104_04376.moogLyapunov_isLyapunovC1`,
  `Papers.arxiv_2104_04376.moogLyapunov_isLyapunovC2`,
  `Papers.arxiv_2104_04376.moogLyapunov_isLyapunovC4`,
  `Papers.arxiv_2104_04376.hasFDerivAt_moogLyapunovW`,
  `Papers.arxiv_2104_04376.fderiv_moogLyapunovW_apply`,
  `Papers.arxiv_2104_04376.fderiv_moogLyapunov_apply`,
  `Papers.arxiv_2104_04376.hasDerivAt_moogLyapunov_comp`.

## Source correspondence

From `arxiv_techreport_vcf.tex` (Section 3, lines 153–203):
- Diagonal scaling, `\eqref{zdef}`, `\eqref{gdef}` (lines 155–188):
  `Papers.arxiv_2104_04376.nlScaleMatrix`, `Papers.arxiv_2104_04376.nlZVec`,
  `Papers.arxiv_2104_04376.nlG`, `Papers.arxiv_2104_04376.nlQMatrix`,
  `Papers.arxiv_2104_04376.nlScaleMatrix_toEuclideanLin_moogVCFOfAlpha`,
  `Papers.arxiv_2104_04376.nlG_bounds_of_le_one`,
  `Papers.arxiv_2104_04376.nlG_bounds_of_one_le`.
- Lyapunov function `\eqref{Lyapunov_def}`, `(C1)`–`(C2)`–`(C4)`, gradient, and directional/time
  derivatives `\dot{V} = \omega_0 z^T Q_s z` (lines 189–203):
  `Papers.arxiv_2104_04376.moogLyapunovW`,
  `Papers.arxiv_2104_04376.moogLyapunov`,
  `Papers.arxiv_2104_04376.moogLyapunovW_isLyapunovC1`,
  `Papers.arxiv_2104_04376.moogLyapunovW_isLyapunovC2`,
  `Papers.arxiv_2104_04376.moogLyapunovW_isLyapunovC4`,
  `Papers.arxiv_2104_04376.hasFDerivAt_moogLyapunovW`,
  `Papers.arxiv_2104_04376.fderiv_moogLyapunovW_apply`,
  `Papers.arxiv_2104_04376.fderiv_moogLyapunov_apply`.

## Formalization notes

None in this half of Section 3 (the endpoint failure of `\lambda_{G, \max} < 2/d` and `(C3)'` at
`\alpha = \sqrt{2}` occurs in Section 3.1, lines 220–243).
-/

public section

namespace Papers.arxiv_2104_04376

open Filter Matrix Metric Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### 1. Diagonal Scaling, Vector `z`, Function `g`, and Matrix `Q` -/

section ScalingAndFactorization

/-- Diagonal scaling matrix `D = diag(1, d, d^2, d^3)` mapping `x` to `w = D x`. -/
def nlScaleMatrix (d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, d, d ^ 2, d ^ 3]

/-- Definitional equation for `Papers.arxiv_2104_04376.nlScaleMatrix`. -/
theorem nlScaleMatrix_def (d : ℝ) :
    nlScaleMatrix d = Matrix.diagonal ![1, d, d ^ 2, d ^ 3] := by rfl

/-- Entrywise application of `Papers.arxiv_2104_04376.nlScaleMatrix` as a Euclidean linear
map. -/
@[simp, grind =]
theorem nlScaleMatrix_toEuclideanLin_apply (d : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    (nlScaleMatrix d).toEuclideanLin x i = ![1, d, d ^ 2, d ^ 3] i * x i := by
  simp [nlScaleMatrix_def, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Zeroth coordinate of `nlScaleMatrix d *ᵥ v`. -/
@[simp]
theorem nlScaleMatrix_mulVec_zero (d : ℝ) (v : Fin 4 → ℝ) :
    (nlScaleMatrix d *ᵥ v) 0 = v 0 := by
  simp [nlScaleMatrix_def, Matrix.mulVec_diagonal]

/-- First coordinate of `nlScaleMatrix d *ᵥ v`. -/
@[simp]
theorem nlScaleMatrix_mulVec_one (d : ℝ) (v : Fin 4 → ℝ) :
    (nlScaleMatrix d *ᵥ v) 1 = d * v 1 := by
  simp [nlScaleMatrix_def, Matrix.mulVec_diagonal]

/-- Second coordinate of `nlScaleMatrix d *ᵥ v`. -/
@[simp]
theorem nlScaleMatrix_mulVec_two (d : ℝ) (v : Fin 4 → ℝ) :
    (nlScaleMatrix d *ᵥ v) 2 = d ^ 2 * v 2 := by
  simp [nlScaleMatrix_def, Matrix.mulVec_diagonal]

/-- Third coordinate of `nlScaleMatrix d *ᵥ v`. -/
@[simp]
theorem nlScaleMatrix_mulVec_three (d : ℝ) (v : Fin 4 → ℝ) :
    (nlScaleMatrix d *ᵥ v) 3 = d ^ 3 * v 3 := by
  simp [nlScaleMatrix_def, Matrix.mulVec_diagonal]

/-- Zeroth coordinate of `(nlScaleMatrix d).toEuclideanLin x`. -/
theorem nlScaleMatrix_toEuclideanLin_zero (d : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (nlScaleMatrix d).toEuclideanLin x 0 = x 0 := by simp

/-- First coordinate of `(nlScaleMatrix d).toEuclideanLin x`. -/
theorem nlScaleMatrix_toEuclideanLin_one (d : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (nlScaleMatrix d).toEuclideanLin x 1 = d * x 1 := by simp

/-- Second coordinate of `(nlScaleMatrix d).toEuclideanLin x`. -/
theorem nlScaleMatrix_toEuclideanLin_two (d : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (nlScaleMatrix d).toEuclideanLin x 2 = d ^ 2 * x 2 := by simp

/-- Third coordinate of `(nlScaleMatrix d).toEuclideanLin x`. -/
theorem nlScaleMatrix_toEuclideanLin_three (d : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (nlScaleMatrix d).toEuclideanLin x 3 = d ^ 3 * x 3 := by simp

private lemma nlScaleMatrix_det (d : ℝ) : (nlScaleMatrix d).det = d ^ 6 := by
  rw [nlScaleMatrix_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma nlScaleMatrix_inv {d : ℝ} (hd : d ≠ 0) :
    (nlScaleMatrix d)⁻¹ = Matrix.diagonal ![1, d⁻¹, (d ^ 2)⁻¹, (d ^ 3)⁻¹] := by
  have hmul : nlScaleMatrix d * Matrix.diagonal ![1, d⁻¹, (d ^ 2)⁻¹, (d ^ 3)⁻¹] = 1 := by
    rw [nlScaleMatrix_def, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hd]
  exact Matrix.inv_eq_right_inv hmul

private lemma nlScaleMatrix_toEuclideanLin_inv_apply {d : ℝ} (hd : d ≠ 0)
    (w : EuclideanSpace ℝ (Fin 4)) :
    ((nlScaleMatrix d)⁻¹.toEuclideanLin w) 0 = w 0 ∧
      ((nlScaleMatrix d)⁻¹.toEuclideanLin w) 1 = w 1 / d ∧
      ((nlScaleMatrix d)⁻¹.toEuclideanLin w) 2 = w 2 / d ^ 2 ∧
      ((nlScaleMatrix d)⁻¹.toEuclideanLin w) 3 = w 3 / d ^ 3 := by
  rw [nlScaleMatrix_inv hd]
  simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]

private lemma nlScaleMatrix_inv_toEuclideanLin {d : ℝ} (hd : d ≠ 0)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (nlScaleMatrix d)⁻¹.toEuclideanLin ((nlScaleMatrix d).toEuclideanLin x) = x := by
  have hdet : IsUnit (nlScaleMatrix d).det := by
    rw [nlScaleMatrix_det]
    exact (pow_ne_zero 6 hd).isUnit
  have hmul : (nlScaleMatrix d)⁻¹ * nlScaleMatrix d = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul, Matrix.toLpLin_one,
    LinearMap.id_apply]

private lemma nlScaleMatrix_toEuclideanLin_inv {d : ℝ} (hd : d ≠ 0)
    (w : EuclideanSpace ℝ (Fin 4)) :
    (nlScaleMatrix d).toEuclideanLin ((nlScaleMatrix d)⁻¹.toEuclideanLin w) = w := by
  have hdet : IsUnit (nlScaleMatrix d).det := by
    rw [nlScaleMatrix_det]
    exact (pow_ne_zero 6 hd).isUnit
  have hmul : nlScaleMatrix d * (nlScaleMatrix d)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Injectivity equivalence `(nlScaleMatrix d).toEuclideanLin x = 0 ↔ x = 0` for `d ≠ 0`. -/
theorem nlScaleMatrix_toEuclideanLin_eq_zero_iff {d : ℝ} (hd : d ≠ 0)
    (x : EuclideanSpace ℝ (Fin 4)) : (nlScaleMatrix d).toEuclideanLin x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v i) h
  fin_cases i
  · simpa [nlScaleMatrix_toEuclideanLin_zero] using hi
  · simpa [nlScaleMatrix_toEuclideanLin_one, hd] using hi
  · simpa [nlScaleMatrix_toEuclideanLin_two, hd] using hi
  · simpa [nlScaleMatrix_toEuclideanLin_three, hd] using hi

/-- Scaled hyperbolic-tangent vector `z(w)` in scaled coordinates `w = D x`. -/
noncomputable def nlZVec (α d : ℝ) (w : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ :=
  ![Real.tanh (w 0), d * Real.tanh (w 1 / d),
    d ^ 2 * Real.tanh (w 2 / d ^ 2), (1 / d) * Real.tanh (α ^ 4 * w 3 / d ^ 3)]

/-- Definitional equation for `Papers.arxiv_2104_04376.nlZVec`. -/
theorem nlZVec_def (α d : ℝ) (w : EuclideanSpace ℝ (Fin 4)) :
    nlZVec α d w = ![Real.tanh (w 0), d * Real.tanh (w 1 / d),
      d ^ 2 * Real.tanh (w 2 / d ^ 2), (1 / d) * Real.tanh (α ^ 4 * w 3 / d ^ 3)] := by rfl

/-- Zeroth coordinate of `Papers.arxiv_2104_04376.nlZVec`. -/
@[simp, grind =]
theorem nlZVec_zero (α d : ℝ) (w : EuclideanSpace ℝ (Fin 4)) :
    nlZVec α d w 0 = Real.tanh (w 0) := by rfl

/-- First coordinate of `Papers.arxiv_2104_04376.nlZVec`. -/
@[simp, grind =]
theorem nlZVec_one (α d : ℝ) (w : EuclideanSpace ℝ (Fin 4)) :
    nlZVec α d w 1 = d * Real.tanh (w 1 / d) := by rfl

/-- Second coordinate of `Papers.arxiv_2104_04376.nlZVec`. -/
@[simp, grind =]
theorem nlZVec_two (α d : ℝ) (w : EuclideanSpace ℝ (Fin 4)) :
    nlZVec α d w 2 = d ^ 2 * Real.tanh (w 2 / d ^ 2) := by rfl

/-- Third coordinate of `Papers.arxiv_2104_04376.nlZVec`. -/
@[simp, grind =]
theorem nlZVec_three (α d : ℝ) (w : EuclideanSpace ℝ (Fin 4)) :
    nlZVec α d w 3 = (1 / d) * Real.tanh (α ^ 4 * w 3 / d ^ 3) := by rfl

/-- Real hyperbolic tangent vanishes if and only if its argument is zero. -/
theorem tanh_eq_zero_iff {u : ℝ} : Real.tanh u = 0 ↔ u = 0 := by
  conv_lhs => rw [← Real.tanh_zero]
  exact Real.tanh_strictMono.injective.eq_iff

/-- `Papers.arxiv_2104_04376.nlZVec α d w = 0` if and only if `w = 0`, provided `α ≠ 0` and
`d ≠ 0`. -/
theorem nlZVec_eq_zero_iff {α d : ℝ} (hα : α ≠ 0) (hd : d ≠ 0)
    (w : EuclideanSpace ℝ (Fin 4)) : nlZVec α d w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i; have hi := congrFun h i
    fin_cases i
    · simpa [tanh_eq_zero_iff] using hi
    · simpa [hd, tanh_eq_zero_iff] using hi
    · simpa [hd, tanh_eq_zero_iff] using hi
    · simpa [hα, hd, tanh_eq_zero_iff] using hi
  · subst h; ext i; fin_cases i <;> simp

/-- State-dependent nonlinear gain ratio `g(w_4) = d^4 tanh(w_4 / d^3) / tanh(α^4 w_4 / d^3)`,
extended continuously to `d^4 / α^4` at `w_4 = 0`. -/
noncomputable def nlG (α d w4 : ℝ) : ℝ :=
  if w4 = 0 then d ^ 4 / α ^ 4
  else d ^ 4 * Real.tanh (w4 / d ^ 3) / Real.tanh (α ^ 4 * w4 / d ^ 3)

/-- Definitional equation for `Papers.arxiv_2104_04376.nlG`. -/
theorem nlG_def (α d w4 : ℝ) :
    nlG α d w4 =
      if w4 = 0 then d ^ 4 / α ^ 4
      else d ^ 4 * Real.tanh (w4 / d ^ 3) / Real.tanh (α ^ 4 * w4 / d ^ 3) := by rfl

/-- Value of `Papers.arxiv_2104_04376.nlG` at `w_4 = 0`. -/
@[simp, grind =]
theorem nlG_zero (α d : ℝ) : nlG α d 0 = d ^ 4 / α ^ 4 := by simp [nlG_def]

/-- Evaluation of `Papers.arxiv_2104_04376.nlG` away from `w_4 = 0`. -/
theorem nlG_of_ne_zero {α d w4 : ℝ} (hw4 : w4 ≠ 0) :
    nlG α d w4 = d ^ 4 * Real.tanh (w4 / d ^ 3) / Real.tanh (α ^ 4 * w4 / d ^ 3) :=
  ite_eq_right_of_eq_false _ _ (eq_false hw4)

private lemma nlG_neg (α d w4 : ℝ) : nlG α d (-w4) = nlG α d w4 := by
  by_cases hw4 : w4 = 0
  · simp [hw4]
  · rw [nlG_of_ne_zero (neg_ne_zero.mpr hw4), nlG_of_ne_zero hw4]
    simp [neg_div, mul_neg, Real.tanh_neg, div_neg]

private lemma tendsto_tanh_div_id_zero :
    Tendsto (fun x : ℝ ↦ Real.tanh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have hd := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_tanh 0)
  simp only [Real.cosh_zero, one_pow, div_one] at hd
  exact hd.congr fun x ↦ by simp [slope_def_field]

private lemma tendsto_tanh_mul_div_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun w : ℝ ↦ Real.tanh (c * w) / (c * w)) (𝓝[≠] 0) (𝓝 1) := by
  refine tendsto_tanh_div_id_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · exact ((continuous_const.mul (continuous_id : Continuous fun x : ℝ ↦ x)).continuousAt.congr
      (Eventually.of_forall fun _ ↦ rfl)).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
  · filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    exact mul_ne_zero hc hw

/-- Limit of `Papers.arxiv_2104_04376.nlG α d w4` as `w4 → 0` is `d ^ 4 / α ^ 4`. -/
theorem tendsto_nlG_zero {α d : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) :
    Tendsto (nlG α d) (𝓝 0) (𝓝 (d ^ 4 / α ^ 4)) := by
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have h1 : Tendsto (fun w4 : ℝ ↦ Real.tanh (w4 / d ^ 3) / (w4 / d ^ 3)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using tendsto_tanh_mul_div_zero (inv_ne_zero hd3)
  have h2 : Tendsto (fun w4 : ℝ ↦ Real.tanh (α ^ 4 * w4 / d ^ 3) / (α ^ 4 * w4 / d ^ 3))
      (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul, mul_left_comm, mul_assoc] using
      tendsto_tanh_mul_div_zero (mul_ne_zero (pow_ne_zero 4 hα) (inv_ne_zero hd3))
  have hratio : Tendsto (fun w4 : ℝ ↦ (d ^ 4 / α ^ 4) *
      ((Real.tanh (w4 / d ^ 3) / (w4 / d ^ 3)) /
        (Real.tanh (α ^ 4 * w4 / d ^ 3) / (α ^ 4 * w4 / d ^ 3))))
      (𝓝[≠] 0) (𝓝 (d ^ 4 / α ^ 4)) := by
    simpa using tendsto_const_nhds.mul (h1.div h2 one_ne_zero)
  have hcongr : Tendsto (nlG α d) (𝓝[≠] 0) (𝓝 (d ^ 4 / α ^ 4)) := by
    refine hratio.congr' (eventually_nhdsWithin_of_forall fun w4 (hw4 : w4 ≠ 0) ↦ ?_)
    rw [nlG_of_ne_zero hw4]
    have hα4 : α ^ 4 ≠ 0 := pow_ne_zero 4 hα
    field_simp
  rw [← nlG_zero α d] at hcongr ⊢
  exact continuousWithinAt_compl_self.mp hcongr

/-- Continuity of `Papers.arxiv_2104_04376.nlG α d` on `ℝ` for `α ≠ 0` and `d ≠ 0`. -/
@[continuity, fun_prop]
theorem continuous_nlG {α d : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) : Continuous (nlG α d) := by
  rw [continuous_iff_continuousAt]
  intro w4
  by_cases hw4 : w4 = 0
  · subst hw4
    simpa [ContinuousAt, nlG_zero] using tendsto_nlG_zero hα hd
  · have hcont : ContinuousAt
        (fun u : ℝ ↦ d ^ 4 * Real.tanh (u / d ^ 3) / Real.tanh (α ^ 4 * u / d ^ 3)) w4 := by
      refine (continuous_const.mul (Real.continuous_tanh.comp
        (continuous_id.div_const _))).continuousAt.div
        (Real.continuous_tanh.comp ((continuous_const.mul continuous_id).div_const _)).continuousAt
        ?_
      rw [ne_eq, tanh_eq_zero_iff]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero 4 hα) hw4) (pow_ne_zero 3 hd)
    refine hcont.congr (Eventually.mono (isOpen_ne.mem_nhds hw4) fun u hu ↦ ?_)
    exact (nlG_of_ne_zero hu).symm

private lemma mul_tanh_lt_tanh_mul {c u : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hu : 0 < u) :
    c * Real.tanh u < Real.tanh (c * u) := by
  let φ : ℝ → ℝ := fun t ↦ Real.tanh (c * t) - c * Real.tanh t
  have hderiv : ∀ t, HasDerivAt φ
      (c * (1 / Real.cosh (c * t) ^ 2 - 1 / Real.cosh t ^ 2)) t := fun t ↦ by
    have ht1 : HasDerivAt (fun s ↦ Real.tanh (c * s)) (1 / Real.cosh (c * t) ^ 2 * c) t :=
      (Real.hasDerivAt_tanh (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)
    convert ht1.sub ((Real.hasDerivAt_tanh t).const_mul c) using 1
    ring
  have hmono : StrictMonoOn φ (Set.Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at ht
    have hct : c * t < t := by nlinarith
    have hcosh : Real.cosh (c * t) < Real.cosh t :=
      Real.cosh_strictMonoOn (mul_nonneg hc0.le ht.le) ht.le hct
    have hsq : Real.cosh (c * t) ^ 2 < Real.cosh t ^ 2 := by
      have hpos : 0 < Real.cosh (c * t) := Real.cosh_pos _
      nlinarith
    exact mul_pos hc0 (sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos (Real.cosh_pos _)) hsq))
  have hlt : φ 0 < φ u := hmono (Set.mem_Ici.mpr le_rfl) hu.le hu
  dsimp [φ] at hlt
  simp only [mul_zero, Real.tanh_zero, sub_zero] at hlt
  linarith

private lemma nlG_one_eq {d : ℝ} (hd : d ≠ 0) (w4 : ℝ) : nlG 1 d w4 = d ^ 4 := by
  by_cases hw4 : w4 = 0
  · simp [hw4]
  · have hne : Real.tanh (w4 / d ^ 3) ≠ 0 := by
      rw [ne_eq, tanh_eq_zero_iff]
      exact div_ne_zero hw4 (pow_ne_zero 3 hd)
    rw [nlG_of_ne_zero hw4, one_pow, one_mul, mul_div_assoc, div_self hne, mul_one]

/-- Range bounds for `Papers.arxiv_2104_04376.nlG` when `0 < α ≤ 1` (`d^4 ≤ g(w_4) ≤ d^4 / α^4`).
-/
theorem nlG_bounds_of_le_one {α d : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hd : 0 < d) (w4 : ℝ) :
    d ^ 4 ≤ nlG α d w4 ∧ nlG α d w4 ≤ d ^ 4 / α ^ 4 := by
  have hα4_pos : 0 < α ^ 4 := pow_pos hα0 4
  have hα4_le : α ^ 4 ≤ 1 := pow_le_one₀ hα0.le hα1
  have hd4_pos : 0 < d ^ 4 := pow_pos hd 4
  rcases eq_or_lt_of_le hα1 with rfl | hα1_lt
  · simp [nlG_one_eq hd.ne' w4]
  · have hα4_lt : α ^ 4 < 1 := pow_lt_one₀ hα0.le hα1_lt (by norm_num)
    suffices hpos : ∀ u : ℝ, 0 ≤ u → d ^ 4 ≤ nlG α d u ∧ nlG α d u ≤ d ^ 4 / α ^ 4 by
      rcases le_total 0 w4 with hw4 | hw4
      · exact hpos w4 hw4
      · rw [← nlG_neg]
        exact hpos (-w4) (neg_nonneg.mpr hw4)
    intro u hu
    rcases hu.eq_or_lt with rfl | hu_pos
    · rw [nlG_zero]
      exact ⟨(le_div_iff₀ hα4_pos).mpr (by nlinarith), le_rfl⟩
    · rw [nlG_of_ne_zero hu_pos.ne']
      have harg_pos : 0 < u / d ^ 3 := div_pos hu_pos (pow_pos hd 3)
      have ht_den : 0 < Real.tanh (α ^ 4 * u / d ^ 3) := by
        rw [← Real.tanh_zero, Real.tanh_lt_tanh_iff]
        exact div_pos (mul_pos hα4_pos hu_pos) (pow_pos hd 3)
      have h1 : Real.tanh (α ^ 4 * u / d ^ 3) ≤ Real.tanh (u / d ^ 3) := by
        refine Real.tanh_strictMono.monotone ?_
        rw [mul_div_assoc]
        exact mul_le_of_le_one_left harg_pos.le hα4_le
      have h2 : α ^ 4 * Real.tanh (u / d ^ 3) ≤ Real.tanh (α ^ 4 * u / d ^ 3) := by
        have hm := mul_tanh_lt_tanh_mul hα4_pos hα4_lt harg_pos
        rw [← mul_div_assoc] at hm
        exact hm.le
      refine ⟨(le_div_iff₀ ht_den).mpr (mul_le_mul_of_nonneg_left h1 hd4_pos.le), ?_⟩
      rw [div_le_div_iff₀ ht_den hα4_pos]
      nlinarith

/-- Strict lower bound `d^4 / α^4 < g(w_4)` when `1 < α`, `0 < d`, and `w_4 ≠ 0`. -/
theorem nlG_strict_gt_one_of_one_lt_of_ne_zero {α d w4 : ℝ}
    (hα1 : 1 < α) (hd : 0 < d) (hw4 : w4 ≠ 0) :
    d ^ 4 / α ^ 4 < nlG α d w4 := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hα4_gt : 1 < α ^ 4 := one_lt_pow₀ hα1 (by norm_num)
  have hα4_pos : 0 < α ^ 4 := pow_pos hα0 4
  have hd4_pos : 0 < d ^ 4 := pow_pos hd 4
  suffices hpos : ∀ u : ℝ, 0 < u → d ^ 4 / α ^ 4 < nlG α d u by
    rcases lt_or_gt_of_ne hw4 with hlt | hgt
    · rw [← nlG_neg]
      exact hpos (-w4) (neg_pos.mpr hlt)
    · exact hpos w4 hgt
  intro u hu
  rw [nlG_of_ne_zero hu.ne']
  have harg_pos : 0 < α ^ 4 * u / d ^ 3 := div_pos (mul_pos hα4_pos hu) (pow_pos hd 3)
  have hm := mul_tanh_lt_tanh_mul (inv_pos.mpr hα4_pos) (inv_lt_one_of_one_lt₀ hα4_gt) harg_pos
  have hinv_arg : (α ^ 4)⁻¹ * (α ^ 4 * u / d ^ 3) = u / d ^ 3 := by field_simp [hα4_pos.ne']
  rw [hinv_arg] at hm
  have ht_den : 0 < Real.tanh (α ^ 4 * u / d ^ 3) := by
    rw [← Real.tanh_zero, Real.tanh_lt_tanh_iff]
    exact harg_pos
  rw [div_lt_div_iff₀ hα4_pos ht_den]
  have hm2 : Real.tanh (α ^ 4 * u / d ^ 3) < α ^ 4 * Real.tanh (u / d ^ 3) := by
    have := mul_lt_mul_of_pos_left hm hα4_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hα4_pos.ne', one_mul] at this
  nlinarith

/-- Range bounds for `Papers.arxiv_2104_04376.nlG` when `1 ≤ α` (`d^4 / α^4 ≤ g(w_4) ≤ d^4`). -/
theorem nlG_bounds_of_one_le {α d : ℝ} (hα1 : 1 ≤ α) (hd : 0 < d) (w4 : ℝ) :
    d ^ 4 / α ^ 4 ≤ nlG α d w4 ∧ nlG α d w4 ≤ d ^ 4 := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have hα4_pos : 0 < α ^ 4 := pow_pos hα0 4
  have hα4_ge : 1 ≤ α ^ 4 := one_le_pow₀ hα1
  have hd4_pos : 0 < d ^ 4 := pow_pos hd 4
  rcases eq_or_lt_of_le hα1 with rfl | hα1_gt
  · simp [nlG_one_eq hd.ne' w4]
  · refine ⟨?_, ?_⟩
    · by_cases hw4 : w4 = 0
      · simp [hw4]
      · exact (nlG_strict_gt_one_of_one_lt_of_ne_zero hα1_gt hd hw4).le
    · suffices hpos : ∀ u : ℝ, 0 ≤ u → nlG α d u ≤ d ^ 4 by
        rcases le_total 0 w4 with hw4 | hw4
        · exact hpos w4 hw4
        · rw [← nlG_neg]
          exact hpos (-w4) (neg_nonneg.mpr hw4)
      intro u hu
      rcases hu.eq_or_lt with rfl | hu_pos
      · rw [nlG_zero]
        exact div_le_self hd4_pos.le hα4_ge
      · rw [nlG_of_ne_zero hu_pos.ne']
        have harg_pos : 0 < u / d ^ 3 := div_pos hu_pos (pow_pos hd 3)
        have ht_den : 0 < Real.tanh (α ^ 4 * u / d ^ 3) := by
          rw [← Real.tanh_zero, Real.tanh_lt_tanh_iff]
          exact div_pos (mul_pos hα4_pos hu_pos) (pow_pos hd 3)
        have hle : Real.tanh (u / d ^ 3) ≤ Real.tanh (α ^ 4 * u / d ^ 3) := by
          refine Real.tanh_strictMono.monotone ?_
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left harg_pos.le hα4_ge
        exact (div_le_iff₀ ht_den).mpr (mul_le_mul_of_nonneg_left hle hd4_pos.le)

/-- Skew-circulant-like matrix `Q(d, g)` appearing in the scaled factorization `ω₀ • Q z`. -/
def nlQMatrix (d g : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => -1 | 0, 3 => -d
    | 1, 0 => d  | 1, 1 => -1
    | 2, 1 => d  | 2, 2 => -1
    | 3, 2 => d  | 3, 3 => -g
    | _, _ => 0

/-- Definitional equation for `Papers.arxiv_2104_04376.nlQMatrix`. -/
theorem nlQMatrix_def (d g : ℝ) :
    nlQMatrix d g = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => -1 | 0, 3 => -d
      | 1, 0 => d  | 1, 1 => -1
      | 2, 1 => d  | 2, 2 => -1
      | 3, 2 => d  | 3, 3 => -g
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2104_04376.nlQMatrix`. -/
@[simp, grind =]
theorem nlQMatrix_apply (d g : ℝ) (i j : Fin 4) :
    nlQMatrix d g i j = match i.1, j.1 with
      | 0, 0 => -1 | 0, 3 => -d
      | 1, 0 => d  | 1, 1 => -1
      | 2, 1 => d  | 2, 2 => -1
      | 3, 2 => d  | 3, 3 => -g
      | _, _ => 0 := by rfl

/-- Explicit values of all 16 entries of `Papers.arxiv_2104_04376.nlQMatrix d g`. -/
theorem nlQMatrix_eval (d g : ℝ) :
    nlQMatrix d g 0 0 = -1 ∧ nlQMatrix d g 0 1 = 0 ∧ nlQMatrix d g 0 2 = 0 ∧
      nlQMatrix d g 0 3 = -d ∧ nlQMatrix d g 1 0 = d ∧ nlQMatrix d g 1 1 = -1 ∧
      nlQMatrix d g 1 2 = 0 ∧ nlQMatrix d g 1 3 = 0 ∧ nlQMatrix d g 2 0 = 0 ∧
      nlQMatrix d g 2 1 = d ∧ nlQMatrix d g 2 2 = -1 ∧ nlQMatrix d g 2 3 = 0 ∧
      nlQMatrix d g 3 0 = 0 ∧ nlQMatrix d g 3 1 = 0 ∧ nlQMatrix d g 3 2 = d ∧
      nlQMatrix d g 3 3 = -g := by
  repeat' first | rfl | constructor

/-- Symmetric part `Q_s = (1 / 2) • (Q + Qᵀ)` of `Papers.arxiv_2104_04376.nlQMatrix`. -/
noncomputable def nlQSymmMatrix (d g : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (nlQMatrix d g + (nlQMatrix d g)ᵀ)

/-- Definitional equation for `Papers.arxiv_2104_04376.nlQSymmMatrix`. -/
theorem nlQSymmMatrix_def (d g : ℝ) :
    nlQSymmMatrix d g = (1 / 2 : ℝ) • (nlQMatrix d g + (nlQMatrix d g)ᵀ) := by rfl

/-- Entrywise formula for `Papers.arxiv_2104_04376.nlQSymmMatrix`. -/
theorem nlQSymmMatrix_apply (d g : ℝ) (i j : Fin 4) :
    nlQSymmMatrix d g i j = (1 / 2 : ℝ) * (nlQMatrix d g i j + nlQMatrix d g j i) := by
  simp [nlQSymmMatrix_def]

/-- Symmetry (Hermiticity) of `Papers.arxiv_2104_04376.nlQSymmMatrix d g`. -/
theorem isHermitian_nlQSymmMatrix (d g : ℝ) : (nlQSymmMatrix d g).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  ext i j
  simp only [nlQSymmMatrix_def, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private lemma dotProduct_nlQSymmMatrix_mulVec (d g : ℝ) (z : Fin 4 → ℝ) :
    z ⬝ᵥ (nlQSymmMatrix d g *ᵥ z) = z ⬝ᵥ (nlQMatrix d g *ᵥ z) := by
  have hT : z ⬝ᵥ ((nlQMatrix d g)ᵀ *ᵥ z) = z ⬝ᵥ (nlQMatrix d g *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [nlQSymmMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, hT, smul_eq_mul]
  ring

/-- Exact ODE factorization `D (f (D⁻¹ w)) = ω₀ • Q(d, g(w_4)) z(w)` under diagonal scaling
`w = D x` (for `α ≠ 0`, `d ≠ 0`). -/
theorem nlScaleMatrix_toEuclideanLin_moogVCFOfAlpha {ω₀ α d : ℝ} (hα : α ≠ 0) (hd : d ≠ 0)
    (w : EuclideanSpace ℝ (Fin 4)) :
    (nlScaleMatrix d).toEuclideanLin
        (moogVCFOfAlpha ω₀ α ((nlScaleMatrix d)⁻¹.toEuclideanLin w)) =
      ω₀ • WithLp.toLp 2 (nlQMatrix d (nlG α d (w 3)) *ᵥ nlZVec α d w) := by
  obtain ⟨hx0, hx1, hx2, hx3⟩ := nlScaleMatrix_toEuclideanLin_inv_apply hd w
  rw [PiLp.ext_iff]
  intro i
  change (nlScaleMatrix d *ᵥ (moogVCFOfAlpha ω₀ α ((nlScaleMatrix d)⁻¹.toEuclideanLin w)).ofLp)
      i =
    ω₀ * (nlQMatrix d (nlG α d (w 3)) *ᵥ nlZVec α d w) i
  fin_cases i <;> dsimp
  · rw [nlScaleMatrix_mulVec_zero, moogVCFOfAlpha_apply_zero, hx0, hx3]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, nlQMatrix_eval,
      nlZVec_zero, nlZVec_one, nlZVec_two, nlZVec_three]
    rw [show α ^ 4 * (w 3 / d ^ 3) = α ^ 4 * w 3 / d ^ 3 by ring]
    field_simp [hd]; ring
  · rw [nlScaleMatrix_mulVec_one, moogVCFOfAlpha_apply_one, hx0, hx1]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, nlQMatrix_eval,
      nlZVec_zero, nlZVec_one, nlZVec_two, nlZVec_three]
    ring
  · rw [nlScaleMatrix_mulVec_two, moogVCFOfAlpha_apply_two, hx1, hx2]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, nlQMatrix_eval,
      nlZVec_zero, nlZVec_one, nlZVec_two, nlZVec_three]
    ring
  · rw [nlScaleMatrix_mulVec_three, moogVCFOfAlpha_apply_three, hx2, hx3]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, nlQMatrix_eval,
      nlZVec_zero, nlZVec_one, nlZVec_two, nlZVec_three]
    have hterm : nlG α d (w 3) * (1 / d * Real.tanh (α ^ 4 * w 3 / d ^ 3)) =
        d ^ 3 * Real.tanh (w 3 / d ^ 3) := by
      by_cases hw3 : w 3 = 0
      · simp [hw3]
      · have hne : Real.tanh (α ^ 4 * w 3 / d ^ 3) ≠ 0 := by
          rw [ne_eq, tanh_eq_zero_iff]
          exact div_ne_zero (mul_ne_zero (pow_ne_zero 4 hα) hw3) (pow_ne_zero 3 hd)
        rw [nlG_of_ne_zero hw3]
        calc
          d ^ 4 * Real.tanh (w 3 / d ^ 3) / Real.tanh (α ^ 4 * w 3 / d ^ 3) *
              (1 / d * Real.tanh (α ^ 4 * w 3 / d ^ 3))
            = (d ^ 4 / d) * Real.tanh (w 3 / d ^ 3) *
                (Real.tanh (α ^ 4 * w 3 / d ^ 3) / Real.tanh (α ^ 4 * w 3 / d ^ 3)) := by ring
          _ = d ^ 3 * Real.tanh (w 3 / d ^ 3) * 1 := by
                rw [div_self hne, show d ^ 4 / d = d ^ 3 by field_simp [hd]]
          _ = d ^ 3 * Real.tanh (w 3 / d ^ 3) := mul_one _
    linear_combination ω₀ * hterm

/-- Scaled trajectory ODE `\dot{w}(t) = \omega_0 Q(d, g(w_4(t))) z(w(t))` along any solution
`x` of `Papers.arxiv_2104_04376.moogVCFOfAlpha` when `α ≠ 0` and `d ≠ 0`. -/
theorem hasDerivAt_nlScaleMatrix_comp {ω₀ α d : ℝ} (hα : α ≠ 0) (hd : d ≠ 0)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hx : HasDerivAt x (moogVCFOfAlpha ω₀ α (x t)) t) :
    HasDerivAt (fun s ↦ (nlScaleMatrix d).toEuclideanLin (x s))
      (ω₀ • WithLp.toLp 2
        (nlQMatrix d (nlG α d (((nlScaleMatrix d).toEuclideanLin (x t)) 3)) *ᵥ
          nlZVec α d ((nlScaleMatrix d).toEuclideanLin (x t)))) t := by
  let L := (nlScaleMatrix d).toEuclideanLin.toContinuousLinearMap
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t hx
  have hfact := nlScaleMatrix_toEuclideanLin_moogVCFOfAlpha (ω₀ := ω₀) hα hd
    ((nlScaleMatrix d).toEuclideanLin (x t))
  rw [nlScaleMatrix_inv_toEuclideanLin hd (x t)] at hfact
  simpa [L, Function.comp_def, hfact] using hcomp

end ScalingAndFactorization

/-! ### 2. Nonlinear Lyapunov Function `V`, Gradient, and Directional Derivative -/

section LyapunovFunction

/-- Logarithmic-cosine Lyapunov function `V(w)` in scaled coordinates `w = D x`. -/
noncomputable def moogLyapunovW (α d : ℝ) (w : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.log (Real.cosh (w 0)) +
    d ^ 2 * Real.log (Real.cosh (w 1 / d)) +
    d ^ 4 * Real.log (Real.cosh (w 2 / d ^ 2)) +
    (d ^ 2 / α ^ 4) * Real.log (Real.cosh (α ^ 4 * w 3 / d ^ 3))

/-- Definitional equation for `Papers.arxiv_2104_04376.moogLyapunovW`. -/
theorem moogLyapunovW_def (α d : ℝ) (w : EuclideanSpace ℝ (Fin 4)) :
    moogLyapunovW α d w =
      Real.log (Real.cosh (w 0)) +
        d ^ 2 * Real.log (Real.cosh (w 1 / d)) +
        d ^ 4 * Real.log (Real.cosh (w 2 / d ^ 2)) +
        (d ^ 2 / α ^ 4) * Real.log (Real.cosh (α ^ 4 * w 3 / d ^ 3)) := by rfl

/-- Lyapunov function `V(D x)` in the original state coordinates `x`. -/
noncomputable def moogLyapunov (α d : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  moogLyapunovW α d ((nlScaleMatrix d).toEuclideanLin x)

/-- Definitional equation for `Papers.arxiv_2104_04376.moogLyapunov`. -/
theorem moogLyapunov_def (α d : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    moogLyapunov α d x = moogLyapunovW α d ((nlScaleMatrix d).toEuclideanLin x) := by rfl

/-- Explicit state-coordinate expansion of `Papers.arxiv_2104_04376.moogLyapunov α d x` for
`d ≠ 0`. -/
theorem moogLyapunov_eq {α d : ℝ} (hd : d ≠ 0) (x : EuclideanSpace ℝ (Fin 4)) :
    moogLyapunov α d x =
      Real.log (Real.cosh (x 0)) +
        d ^ 2 * Real.log (Real.cosh (x 1)) +
        d ^ 4 * Real.log (Real.cosh (x 2)) +
        (d ^ 2 / α ^ 4) * Real.log (Real.cosh (α ^ 4 * x 3)) := by
  rw [moogLyapunov_def, moogLyapunovW_def]
  simp only [nlScaleMatrix_toEuclideanLin_zero, nlScaleMatrix_toEuclideanLin_one,
    nlScaleMatrix_toEuclideanLin_two, nlScaleMatrix_toEuclideanLin_three]
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  rw [mul_div_cancel_left₀ _ hd, mul_div_cancel_left₀ _ hd2,
    show α ^ 4 * (d ^ 3 * x 3) / d ^ 3 = α ^ 4 * x 3 by field_simp [hd3]]

/-- Smoothness (`C^n`) of `w ↦ log (cosh (c * w j))` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_log_cosh_linear {n : WithTop ℕ∞} (c : ℝ) (j : Fin 4) :
    ContDiff ℝ n fun w : EuclideanSpace ℝ (Fin 4) ↦ Real.log (Real.cosh (c * w j)) := by
  have hc : ContDiff ℝ n fun w : EuclideanSpace ℝ (Fin 4) ↦ Real.cosh (c * w j) :=
    Real.contDiff_cosh.comp (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
  exact hc.log fun w ↦ (Real.cosh_pos _).ne'

/-- Smoothness (`C^∞`) of `Papers.arxiv_2104_04376.moogLyapunovW α d`. -/
theorem contDiff_moogLyapunovW {n : WithTop ℕ∞} (α d : ℝ) :
    ContDiff ℝ n (moogLyapunovW α d) := by
  rw [show moogLyapunovW α d = fun w : EuclideanSpace ℝ (Fin 4) ↦
      Real.log (Real.cosh (1 * w 0)) +
        d ^ 2 * Real.log (Real.cosh (d⁻¹ * w 1)) +
        d ^ 4 * Real.log (Real.cosh ((d ^ 2)⁻¹ * w 2)) +
        (d ^ 2 / α ^ 4) * Real.log (Real.cosh ((α ^ 4 / d ^ 3) * w 3)) from funext fun w ↦ by
    simp [moogLyapunovW_def, div_eq_inv_mul, mul_assoc]]
  exact (((contDiff_log_cosh_linear 1 0).add
    (contDiff_const.mul (contDiff_log_cosh_linear d⁻¹ 1))).add
    (contDiff_const.mul (contDiff_log_cosh_linear (d ^ 2)⁻¹ 2))).add
    (contDiff_const.mul (contDiff_log_cosh_linear (α ^ 4 / d ^ 3) 3))

/-- Smoothness (`C^∞`) of `Papers.arxiv_2104_04376.moogLyapunov α d`. -/
theorem contDiff_moogLyapunov {n : WithTop ℕ∞} (α d : ℝ) :
    ContDiff ℝ n (moogLyapunov α d) :=
  (contDiff_moogLyapunovW α d).comp
    (nlScaleMatrix d).toEuclideanLin.toContinuousLinearMap.contDiff

/-- Condition `(C1)` in scaled coordinates: `moogLyapunovW α d 0 = 0`. -/
theorem moogLyapunovW_isLyapunovC1 (α d : ℝ) : IsLyapunovC1 (moogLyapunovW α d) := by
  rw [isLyapunovC1_iff, moogLyapunovW_def]
  simp

/-- Condition `(C1)`: `moogLyapunov α d 0 = 0`. -/
theorem moogLyapunov_isLyapunovC1 (α d : ℝ) : IsLyapunovC1 (moogLyapunov α d) := by
  rw [isLyapunovC1_iff, moogLyapunov_def, map_zero, moogLyapunovW_def]
  simp

/-- Condition `(C2)`: `0 < moogLyapunov α d x` for all `x ≠ 0` when `0 < α` and `0 < d`. -/
theorem moogLyapunov_isLyapunovC2 {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    IsLyapunovC2 (moogLyapunov α d) := by
  rw [isLyapunovC2_iff]
  intro x hx
  rw [moogLyapunov_eq hd.ne']
  have hnn0 : 0 ≤ Real.log (Real.cosh (x 0)) := Real.log_nonneg (Real.one_le_cosh _)
  have hnn1 : 0 ≤ d ^ 2 * Real.log (Real.cosh (x 1)) :=
    mul_nonneg (sq_nonneg d) (Real.log_nonneg (Real.one_le_cosh _))
  have hnn2 : 0 ≤ d ^ 4 * Real.log (Real.cosh (x 2)) :=
    mul_nonneg (pow_nonneg hd.le 4) (Real.log_nonneg (Real.one_le_cosh _))
  have hnn3 : 0 ≤ (d ^ 2 / α ^ 4) * Real.log (Real.cosh (α ^ 4 * x 3)) :=
    mul_nonneg (div_nonneg (sq_nonneg d) (pow_nonneg hα.le 4))
      (Real.log_nonneg (Real.one_le_cosh _))
  have hne : ∃ i : Fin 4, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (PiLp.ext hall)
  obtain ⟨i, hi⟩ := hne
  fin_cases i <;> dsimp at hi
  · linarith [Real.log_pos (Real.one_lt_cosh.mpr hi)]
  · linarith [mul_pos (sq_pos_of_pos hd) (Real.log_pos (Real.one_lt_cosh.mpr hi))]
  · linarith [mul_pos (pow_pos hd 4) (Real.log_pos (Real.one_lt_cosh.mpr hi))]
  · linarith [mul_pos (div_pos (sq_pos_of_pos hd) (pow_pos hα 4))
      (Real.log_pos (Real.one_lt_cosh.mpr (mul_ne_zero (pow_ne_zero 4 hα.ne') hi)))]

/-- Condition `(C2)` in scaled coordinates: `0 < moogLyapunovW α d w` for all `w ≠ 0` when `0 < α`
and `0 < d`. -/
theorem moogLyapunovW_isLyapunovC2 {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    IsLyapunovC2 (moogLyapunovW α d) := by
  rw [isLyapunovC2_iff]
  intro w hw
  let x := (nlScaleMatrix d)⁻¹.toEuclideanLin w
  have hwx : (nlScaleMatrix d).toEuclideanLin x = w := nlScaleMatrix_toEuclideanLin_inv hd.ne' w
  have hx : x ≠ 0 := by
    intro hx0
    apply hw
    rw [← hwx, hx0, map_zero]
  have hpos : 0 < moogLyapunov α d x :=
    (isLyapunovC2_iff (V := moogLyapunov α d)).mp (moogLyapunov_isLyapunovC2 hα hd) x hx
  rw [moogLyapunov_def] at hpos
  rw [hwx] at hpos
  exact hpos

/-- Euclidean norm bound `‖x‖ ≤ |x 0| + |x 1| + |x 2| + |x 3|` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem norm_le_sum_abs_fin4 (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ≤ |x 0| + |x 1| + |x 2| + |x 3| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have hsq : ∀ t : ℝ, t ^ 2 = |t| ^ 2 := fun t ↦ (sq_abs t).symm
  rw [hsq (x 0), hsq (x 1), hsq (x 2), hsq (x 3)]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]

/-- Condition `(C4)`: `moogLyapunov α d` is radially unbounded when `0 < α` and `0 < d`. -/
theorem moogLyapunov_isLyapunovC4 {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    IsLyapunovC4 (moogLyapunov α d) := by
  rw [isLyapunovC4_iff_forall_exists_norm_le]
  intro M
  let c : ℝ := min 1 (min (d ^ 2) (d ^ 4))
  have hc_pos : 0 < c := lt_min one_pos (lt_min (sq_pos_of_pos hd) (pow_pos hd 4))
  let C₀ : ℝ := (1 + d ^ 2 + d ^ 4 + d ^ 2 / α ^ 4) * Real.log 2
  refine ⟨max ((M + C₀) / c) 0, fun x hx ↦ ?_⟩
  have hRx : (M + C₀) / c ≤ ‖x‖ := (le_max_left _ 0).trans hx
  have h0 := Real.abs_sub_log_two_le_log_cosh (x 0)
  have h1 := Real.abs_sub_log_two_le_log_cosh (x 1)
  have h2 := Real.abs_sub_log_two_le_log_cosh (x 2)
  have h3 := Real.abs_sub_log_two_le_log_cosh (α ^ 4 * x 3)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hα.le 4)] at h3
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  have hd4 : 0 ≤ d ^ 4 := pow_nonneg hd.le 4
  have hda : 0 ≤ d ^ 2 / α ^ 4 := div_nonneg hd2 (pow_nonneg hα.le 4)
  have hlin : c * (|x 0| + |x 1| + |x 2| + |x 3|) ≤
      |x 0| + d ^ 2 * |x 1| + d ^ 4 * |x 2| + d ^ 2 * |x 3| := by
    have hc0 : c ≤ 1 := min_le_left _ _
    have hc1 : c ≤ d ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hc2 : c ≤ d ^ 4 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]
  have hmul1 : d ^ 2 * (|x 1| - Real.log 2) ≤ d ^ 2 * Real.log (Real.cosh (x 1)) :=
    mul_le_mul_of_nonneg_left h1 hd2
  have hmul2 : d ^ 4 * (|x 2| - Real.log 2) ≤ d ^ 4 * Real.log (Real.cosh (x 2)) :=
    mul_le_mul_of_nonneg_left h2 hd4
  have hmul3 : (d ^ 2 / α ^ 4) * (α ^ 4 * |x 3| - Real.log 2) ≤
      (d ^ 2 / α ^ 4) * Real.log (Real.cosh (α ^ 4 * x 3)) :=
    mul_le_mul_of_nonneg_left h3 hda
  have hcancel : (d ^ 2 / α ^ 4) * (α ^ 4 * |x 3| - Real.log 2) =
      d ^ 2 * |x 3| - (d ^ 2 / α ^ 4) * Real.log 2 := by field_simp [hα.ne']
  have hcx : c * ‖x‖ ≤ c * (|x 0| + |x 1| + |x 2| + |x 3|) :=
    mul_le_mul_of_nonneg_left (norm_le_sum_abs_fin4 x) hc_pos.le
  have hMc : M + C₀ ≤ c * ‖x‖ := by
    calc M + C₀ = c * ((M + C₀) / c) := by field_simp [hc_pos.ne']
      _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_left hRx hc_pos.le
  rw [moogLyapunov_eq hd.ne']
  dsimp [C₀] at hMc
  linarith

/-- Condition `(C4)` in scaled coordinates: `moogLyapunovW α d` is radially unbounded when `0 < α`
and `0 < d`. -/
theorem moogLyapunovW_isLyapunovC4 {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    IsLyapunovC4 (moogLyapunovW α d) := by
  rw [isLyapunovC4_iff_forall_exists_norm_le]
  intro M
  obtain ⟨R, hR⟩ := isLyapunovC4_iff_forall_exists_norm_le.mp (moogLyapunov_isLyapunovC4 hα hd) M
  let L := (nlScaleMatrix d).toEuclideanLin.toContinuousLinearMap
  let K : ℝ := max ‖L‖ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K * max R 0, fun w hw ↦ ?_⟩
  let x := (nlScaleMatrix d)⁻¹.toEuclideanLin w
  have hwx : L x = w := nlScaleMatrix_toEuclideanLin_inv hd.ne' w
  have hnorm : K * max R 0 ≤ K * ‖x‖ := by
    calc K * max R 0 ≤ ‖w‖ := hw
      _ = ‖L x‖ := by rw [hwx]
      _ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
      _ ≤ K * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
  have hRx : R ≤ ‖x‖ := (le_max_left R 0).trans ((mul_le_mul_iff_of_pos_left hK_pos).mp hnorm)
  have hV := hR x hRx
  rw [moogLyapunov_def] at hV
  change M ≤ moogLyapunovW α d (L x) at hV
  rw [hwx] at hV
  exact hV

/-- Fréchet derivative of `w ↦ log (cosh (c * w j))` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem hasFDerivAt_log_cosh_coord (c : ℝ) (j : Fin 4) (w : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) ↦ Real.log (Real.cosh (c * u j)))
      ((Real.tanh (c * w j) * c) • (EuclideanSpace.proj (𝕜 := ℝ) j)) w := by
  have hl := (Real.hasDerivAt_log_cosh (c * w j)).comp_hasFDerivAt w
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul c)
  rwa [smul_smul] at hl

/-- Exact gradient `\nabla_w V = z` of `Papers.arxiv_2104_04376.moogLyapunovW`. -/
theorem hasFDerivAt_moogLyapunovW (α d : ℝ) (w : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (moogLyapunovW α d) (innerSL ℝ (WithLp.toLp 2 (nlZVec α d w))) w := by
  have hd0 := hasFDerivAt_log_cosh_coord 1 0 w
  have hd1 := (hasFDerivAt_log_cosh_coord d⁻¹ 1 w).const_mul (d ^ 2)
  have hd2 := (hasFDerivAt_log_cosh_coord (d ^ 2)⁻¹ 2 w).const_mul (d ^ 4)
  have hd3 := (hasFDerivAt_log_cosh_coord (α ^ 4 / d ^ 3) 3 w).const_mul (d ^ 2 / α ^ 4)
  have hsum := ((hd0.add hd1).add hd2).add hd3
  have hfun : ((((fun u : EuclideanSpace ℝ (Fin 4) ↦ Real.log (Real.cosh (1 * u 0))) +
        fun u ↦ d ^ 2 * Real.log (Real.cosh (d⁻¹ * u 1))) +
        fun u ↦ d ^ 4 * Real.log (Real.cosh ((d ^ 2)⁻¹ * u 2))) +
        fun u ↦ (d ^ 2 / α ^ 4) * Real.log (Real.cosh ((α ^ 4 / d ^ 3) * u 3))) =
      moogLyapunovW α d := funext fun u ↦ by
    simp [moogLyapunovW_def, div_eq_inv_mul, mul_assoc]
  rw [hfun] at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply,
    conj_trivial, nlZVec_zero, nlZVec_one, nlZVec_two, nlZVec_three,
    add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, one_mul]
  have h1 : d ^ 2 * (Real.tanh (d⁻¹ * w 1) * d⁻¹ * v 1) = d * Real.tanh (w 1 / d) * v 1 := by
    by_cases hd : d = 0
    · simp [hd]
    · field_simp [hd]
  have h2 : d ^ 4 * (Real.tanh ((d ^ 2)⁻¹ * w 2) * (d ^ 2)⁻¹ * v 2) =
      d ^ 2 * Real.tanh (w 2 / d ^ 2) * v 2 := by
    by_cases hd : d = 0
    · simp [hd]
    · field_simp [pow_ne_zero 2 hd]
  have h3 : (d ^ 2 / α ^ 4) * (Real.tanh (α ^ 4 / d ^ 3 * w 3) * (α ^ 4 / d ^ 3) * v 3) =
      1 / d * Real.tanh (α ^ 4 * w 3 / d ^ 3) * v 3 := by
    by_cases hd : d = 0
    · simp [hd]
    · by_cases hα : α = 0
      · simp [hα]
      · field_simp [hd, pow_ne_zero 4 hα]
  linarith

/-- Directional derivative of `Papers.arxiv_2104_04376.moogLyapunovW` along the scaled Moog VCF
vector field `D f(D⁻¹ w)`, yielding `\dot{V} = \omega_0 z^T Q_s z`. -/
theorem fderiv_moogLyapunovW_apply {α d : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) (ω₀ : ℝ)
    (w : EuclideanSpace ℝ (Fin 4)) :
    (fderiv ℝ (moogLyapunovW α d) w)
        ((nlScaleMatrix d).toEuclideanLin
          (moogVCFOfAlpha ω₀ α ((nlScaleMatrix d)⁻¹.toEuclideanLin w))) =
      ω₀ * (nlZVec α d w ⬝ᵥ (nlQSymmMatrix d (nlG α d (w 3)) *ᵥ nlZVec α d w)) := by
  rw [(hasFDerivAt_moogLyapunovW α d w).fderiv, innerSL_apply_apply,
    nlScaleMatrix_toEuclideanLin_moogVCFOfAlpha (ω₀ := ω₀) hα hd w]
  change ⟪WithLp.toLp 2 (nlZVec α d w),
    ω₀ • WithLp.toLp 2 (nlQMatrix d (nlG α d (w 3)) *ᵥ nlZVec α d w)⟫ = _
  rw [inner_smul_right, EuclideanSpace.inner_toLp_toLp]
  simp only [star_trivial]
  rw [dotProduct_comm, dotProduct_nlQSymmMatrix_mulVec]

/-- Directional derivative of `Papers.arxiv_2104_04376.moogLyapunov` along
`Papers.arxiv_2104_04376.moogVCFOfAlpha`. -/
theorem fderiv_moogLyapunov_apply {α d : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) (ω₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    (fderiv ℝ (moogLyapunov α d) x) (moogVCFOfAlpha ω₀ α x) =
      ω₀ * (nlZVec α d ((nlScaleMatrix d).toEuclideanLin x) ⬝ᵥ
        (nlQSymmMatrix d (nlG α d (((nlScaleMatrix d).toEuclideanLin x) 3)) *ᵥ
          nlZVec α d ((nlScaleMatrix d).toEuclideanLin x))) := by
  let L := (nlScaleMatrix d).toEuclideanLin.toContinuousLinearMap
  let w := (nlScaleMatrix d).toEuclideanLin x
  have hfd : HasFDerivAt (moogLyapunov α d)
      ((innerSL ℝ (WithLp.toLp 2 (nlZVec α d w))).comp L) x :=
    (hasFDerivAt_moogLyapunovW α d w).comp x L.hasFDerivAt
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hfact := nlScaleMatrix_toEuclideanLin_moogVCFOfAlpha (ω₀ := ω₀) hα hd w
  rw [nlScaleMatrix_inv_toEuclideanLin hd x] at hfact
  change ⟪WithLp.toLp 2 (nlZVec α d w), (nlScaleMatrix d).toEuclideanLin (moogVCFOfAlpha ω₀ α x)⟫ =
    _
  rw [hfact, inner_smul_right, EuclideanSpace.inner_toLp_toLp]
  simp only [star_trivial]
  rw [dotProduct_comm, dotProduct_nlQSymmMatrix_mulVec]

/-- Time derivative of `Papers.arxiv_2104_04376.moogLyapunov` along any ODE solution of
`Papers.arxiv_2104_04376.moogVCFOfAlpha`. -/
theorem hasDerivAt_moogLyapunov_comp {ω₀ α d : ℝ} (hα : α ≠ 0) (hd : d ≠ 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {t : ℝ}
    (hγ : HasDerivAt γ (moogVCFOfAlpha ω₀ α (γ t)) t) :
    HasDerivAt (fun s ↦ moogLyapunov α d (γ s))
      (ω₀ * (nlZVec α d ((nlScaleMatrix d).toEuclideanLin (γ t)) ⬝ᵥ
        (nlQSymmMatrix d (nlG α d (((nlScaleMatrix d).toEuclideanLin (γ t)) 3)) *ᵥ
          nlZVec α d ((nlScaleMatrix d).toEuclideanLin (γ t))))) t := by
  have hdiff : HasFDerivAt (moogLyapunov α d) (fderiv ℝ (moogLyapunov α d) (γ t)) (γ t) :=
    ((contDiff_moogLyapunov (n := 1) α d).differentiable one_ne_zero (γ t)).hasFDerivAt
  have hcomp := hdiff.comp_hasDerivAt t hγ
  rwa [fderiv_moogLyapunov_apply hα hd ω₀ (γ t)] at hcomp

end LyapunovFunction

end Papers.arxiv_2104_04376
