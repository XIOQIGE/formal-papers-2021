module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabrio Rizzuti, Tristan van Leeuwen,
   "WaRIance: wavefield reconstruction inversion with stochastic variable projection",
   arXiv:2112.10550, https://arxiv.org/abs/2112.10550. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2112_10550.DualVariableProjection
public import Papers.arxiv_2112_10550.ProbabilisticWRI
public import Papers.arxiv_2112_10550.StochasticSketch

/-!
# Source-Focusing Covariance, Focusing-Power Trade-Off, and Non-Degenerate Witnesses

Formalizes the spatially dependent source-focusing covariance $\Sigma_{\mathrm{q}}^{\alpha}$,
its spatial decay and focusing-power trade-off properties from Sections 5–6,
the end-to-end stochastic variable-projection gradient equivalence of Algorithm 1, and an
explicit non-degenerate intended-domain Helmholtz WRI &
WaRIance witness in Rizzuti and van Leeuwen (2021), *WaRIance: wavefield reconstruction inversion
with stochastic variable projection* (`arXiv:2112.10550`), under standard Lean axioms.

## Main declarations

* **Source-focusing covariance and power family**: `sourceFocusingVar`, `sourceFocusingVar_def`,
  `sourceFocusingVar_self`, `sourceFocusingVar_nonneg`, `sourceFocusingVar_pos`,
  `sourceFocusingCov`, `sourceFocusingCov_def`, `sourceFocusingCov_apply`,
  `sourceFocusingCov_posDef`, `sourceFocusingCov_posSemidef`, `sourceFocusingCov_isHermitian`,
  `poweredSourceFocusingCov`, `poweredSourceFocusingCov_def`, `poweredSourceFocusingCov_apply`,
  `poweredSourceFocusingCov_one`, `poweredSourceFocusingCov_zero`,
  `poweredSourceFocusingCov_posDef`, `poweredSourceFocusingCov_posSemidef`, and
  `poweredSourceFocusingCov_isHermitian`.
* **Spatial decay and focusing-power trade-off**: `sourceFocusingVar_le_of_dist_le`,
  `sourceFocusingVar_le_self`, `poweredSourceFocusingVar_ratio_le`, and
  `poweredSourceFocusingVar_dynamicRange_le`.
* **End-to-end Algorithm 1 gradient equivalence**: `stochasticLagrangianMat_eq_wriLagrangian`
  and `warianceAlgorithm1_grad_eq`.
* **Non-degenerate Helmholtz WRI & WaRIance witness**:
  `exists_nontrivial_helmholtz_wariance_witness`.

## Source correspondence

Corresponds to `rizzuti_WaRIance.tex`, Sections 4–6:
* `\label{eq:srcfcs}` (lines 148–152): `sourceFocusingVar`, `sourceFocusingCov`,
  `poweredSourceFocusingCov`, `sourceFocusingCov_posDef`, `poweredSourceFocusingCov_posDef`.
* Focusing-power trade-off (Section 6, line 225): `sourceFocusingVar_le_of_dist_le`,
  `poweredSourceFocusingVar_ratio_le`, `poweredSourceFocusingVar_dynamicRange_le`.
* `\label{alg:WRIstochlr}` (Section 4, lines 129–141): `warianceAlgorithm1_grad_eq`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2112_10550

/-! ### 1. Source-focusing covariance `Σ_q^α` -/

section SourceFocusing

/-- Source-focusing variance weight `σ²(x; xs) = (‖x - xs‖² + δ²)⁻¹`. -/
noncomputable def sourceFocusingVar {d : Type*} [Fintype d]
    (x xs : EuclideanSpace ℝ d) (δ : ℝ) : ℝ :=
  (‖x - xs‖ ^ 2 + δ ^ 2)⁻¹

/-- Definitional unfolding of `sourceFocusingVar`. -/
theorem sourceFocusingVar_def {d : Type*} [Fintype d]
    (x xs : EuclideanSpace ℝ d) (δ : ℝ) :
    sourceFocusingVar x xs δ = (‖x - xs‖ ^ 2 + δ ^ 2)⁻¹ := by
  rw [sourceFocusingVar]

/-- At the source location `x = xs`, the source-focusing variance weight equals `(δ²)⁻¹`. -/
@[simp]
theorem sourceFocusingVar_self {d : Type*} [Fintype d]
    (xs : EuclideanSpace ℝ d) (δ : ℝ) :
    sourceFocusingVar xs xs δ = (δ ^ 2)⁻¹ := by
  simp [sourceFocusingVar_def]

/-- Nonnegativity of `sourceFocusingVar` for all regularization parameters `δ`. -/
theorem sourceFocusingVar_nonneg {d : Type*} [Fintype d]
    (x xs : EuclideanSpace ℝ d) (δ : ℝ) :
    0 ≤ sourceFocusingVar x xs δ := by
  rw [sourceFocusingVar_def]
  positivity

/-- Strict positivity of `sourceFocusingVar` whenever `δ ≠ 0`. -/
theorem sourceFocusingVar_pos {d : Type*} [Fintype d]
    (x xs : EuclideanSpace ℝ d) {δ : ℝ} (hδ : δ ≠ 0) :
    0 < sourceFocusingVar x xs δ := by
  rw [sourceFocusingVar_def]
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  positivity

/-- Diagonal source-focusing covariance matrix `Σ_q = diag(σ²(grid i; xs))`. -/
noncomputable def sourceFocusingCov {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ : ℝ) :
    Matrix nu nu ℝ :=
  Matrix.diagonal (fun i ↦ sourceFocusingVar (grid i) xs δ)

/-- Definitional unfolding of `sourceFocusingCov`. -/
theorem sourceFocusingCov_def {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ : ℝ) :
    sourceFocusingCov grid xs δ =
      Matrix.diagonal (fun i ↦ sourceFocusingVar (grid i) xs δ) := by
  rw [sourceFocusingCov]

/-- Entrywise evaluation of `sourceFocusingCov`. -/
@[simp]
theorem sourceFocusingCov_apply {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ : ℝ) (i j : nu) :
    sourceFocusingCov grid xs δ i j =
      if i = j then sourceFocusingVar (grid i) xs δ else 0 := by
  simp [sourceFocusingCov_def, Matrix.diagonal_apply]

/-- Positive definiteness of `sourceFocusingCov` whenever `δ ≠ 0`. -/
theorem sourceFocusingCov_posDef {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) {δ : ℝ} (hδ : δ ≠ 0) :
    (sourceFocusingCov grid xs δ).PosDef := by
  rw [sourceFocusingCov_def, Matrix.posDef_diagonal_iff]
  intro i
  exact sourceFocusingVar_pos (grid i) xs hδ

/-- Positive semidefiniteness of `sourceFocusingCov` for all `δ`. -/
theorem sourceFocusingCov_posSemidef {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ : ℝ) :
    (sourceFocusingCov grid xs δ).PosSemidef := by
  rw [sourceFocusingCov_def, Matrix.posSemidef_diagonal_iff]
  intro i
  exact sourceFocusingVar_nonneg (grid i) xs δ

/-- Real symmetry (`IsHermitian`) of `sourceFocusingCov`. -/
theorem sourceFocusingCov_isHermitian {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ : ℝ) :
    (sourceFocusingCov grid xs δ).IsHermitian :=
  (sourceFocusingCov_posSemidef grid xs δ).isHermitian

/-- Powered source-focusing covariance matrix `Σ_q^α = diag(σ²(grid i; xs)^α)` with focusing
exponent `α` (`\label{eq:srcfcs}`, line 152). -/
noncomputable def poweredSourceFocusingCov {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ α : ℝ) :
    Matrix nu nu ℝ :=
  Matrix.diagonal (fun i ↦ (sourceFocusingVar (grid i) xs δ) ^ α)

/-- Definitional unfolding of `poweredSourceFocusingCov`. -/
theorem poweredSourceFocusingCov_def {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ α : ℝ) :
    poweredSourceFocusingCov grid xs δ α =
      Matrix.diagonal (fun i ↦ (sourceFocusingVar (grid i) xs δ) ^ α) := by
  rw [poweredSourceFocusingCov]

/-- Entrywise evaluation of `poweredSourceFocusingCov`. -/
@[simp]
theorem poweredSourceFocusingCov_apply {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ α : ℝ) (i j : nu) :
    poweredSourceFocusingCov grid xs δ α i j =
      if i = j then (sourceFocusingVar (grid i) xs δ) ^ α else 0 := by
  simp [poweredSourceFocusingCov_def, Matrix.diagonal_apply]

/-- At exponent `α = 1`, `poweredSourceFocusingCov` reduces to `sourceFocusingCov`. -/
@[simp]
theorem poweredSourceFocusingCov_one {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ : ℝ) :
    poweredSourceFocusingCov grid xs δ 1 = sourceFocusingCov grid xs δ := by
  simp [poweredSourceFocusingCov_def, sourceFocusingCov_def]

/-- At exponent `α = 0`, `poweredSourceFocusingCov` reduces to the identity matrix `1`. -/
@[simp]
theorem poweredSourceFocusingCov_zero {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ : ℝ) :
    poweredSourceFocusingCov grid xs δ 0 = 1 := by
  simp [poweredSourceFocusingCov_def]

/-- Positive definiteness of `poweredSourceFocusingCov` for any exponent `α` whenever `δ ≠ 0`. -/
theorem poweredSourceFocusingCov_posDef {nu d : Type*} [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) {δ : ℝ} (hδ : δ ≠ 0)
    (α : ℝ) :
    (poweredSourceFocusingCov grid xs δ α).PosDef := by
  rw [poweredSourceFocusingCov_def, Matrix.posDef_diagonal_iff]
  intro i
  exact Real.rpow_pos_of_pos (sourceFocusingVar_pos (grid i) xs hδ) α

/-- Positive semidefiniteness of `poweredSourceFocusingCov` for all `δ` and `α`. -/
theorem poweredSourceFocusingCov_posSemidef {nu d : Type*}
    [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ α : ℝ) :
    (poweredSourceFocusingCov grid xs δ α).PosSemidef := by
  rw [poweredSourceFocusingCov_def, Matrix.posSemidef_diagonal_iff]
  intro i
  exact Real.rpow_nonneg (sourceFocusingVar_nonneg (grid i) xs δ) α

/-- Real symmetry (`IsHermitian`) of `poweredSourceFocusingCov`. -/
theorem poweredSourceFocusingCov_isHermitian {nu d : Type*}
    [DecidableEq nu] [Fintype d]
    (grid : nu → EuclideanSpace ℝ d) (xs : EuclideanSpace ℝ d) (δ α : ℝ) :
    (poweredSourceFocusingCov grid xs δ α).IsHermitian :=
  (poweredSourceFocusingCov_posSemidef grid xs δ α).isHermitian

/-! ### 2. Spatial decay and focusing-power trade-off -/

/-- Spatial decay of `sourceFocusingVar`: points farther from `xs` receive smaller variance
weights whenever `δ ≠ 0`. -/
theorem sourceFocusingVar_le_of_dist_le {d : Type*} [Fintype d]
    {x₁ x₂ : EuclideanSpace ℝ d} (xs : EuclideanSpace ℝ d) {δ : ℝ} (hδ : δ ≠ 0)
    (hdist : ‖x₁ - xs‖ ≤ ‖x₂ - xs‖) :
    sourceFocusingVar x₂ xs δ ≤ sourceFocusingVar x₁ xs δ := by
  rw [sourceFocusingVar_def, sourceFocusingVar_def]
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  have hpos : 0 < ‖x₁ - xs‖ ^ 2 + δ ^ 2 := by positivity
  have hle : ‖x₁ - xs‖ ^ 2 + δ ^ 2 ≤ ‖x₂ - xs‖ ^ 2 + δ ^ 2 := by gcongr
  exact inv_anti₀ hpos hle

/-- Global upper bound `sourceFocusingVar x xs δ ≤ (δ²)⁻¹` achieved at `x = xs`. -/
theorem sourceFocusingVar_le_self {d : Type*} [Fintype d]
    (x xs : EuclideanSpace ℝ d) {δ : ℝ} (hδ : δ ≠ 0) :
    sourceFocusingVar x xs δ ≤ (δ ^ 2)⁻¹ := by
  have hdist : ‖xs - xs‖ ≤ ‖x - xs‖ := by simp
  simpa using sourceFocusingVar_le_of_dist_le xs hδ hdist

/-- **Focusing-power spatial localization** (Section 6, line 225): for `δ ≠ 0` and
`‖x₁ - xs‖ ≤ ‖x₂ - xs‖`, increasing the focusing exponent `α₁ ≤ α₂` decreases the far-to-near
variance ratio `(σ²(x₂; xs) / σ²(x₁; xs))^α`, concentrating energy closer to `xs`. -/
theorem poweredSourceFocusingVar_ratio_le {d : Type*} [Fintype d]
    {x₁ x₂ : EuclideanSpace ℝ d} (xs : EuclideanSpace ℝ d) {δ : ℝ} (hδ : δ ≠ 0)
    (hdist : ‖x₁ - xs‖ ≤ ‖x₂ - xs‖) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    (sourceFocusingVar x₂ xs δ) ^ α₂ / (sourceFocusingVar x₁ xs δ) ^ α₂ ≤
      (sourceFocusingVar x₂ xs δ) ^ α₁ / (sourceFocusingVar x₁ xs δ) ^ α₁ := by
  have hv₁ : 0 < sourceFocusingVar x₁ xs δ := sourceFocusingVar_pos x₁ xs hδ
  have hv₂ : 0 < sourceFocusingVar x₂ xs δ := sourceFocusingVar_pos x₂ xs hδ
  have hv_le : sourceFocusingVar x₂ xs δ ≤ sourceFocusingVar x₁ xs δ :=
    sourceFocusingVar_le_of_dist_le xs hδ hdist
  have hr_pos : 0 < sourceFocusingVar x₂ xs δ / sourceFocusingVar x₁ xs δ := div_pos hv₂ hv₁
  have hr_le : sourceFocusingVar x₂ xs δ / sourceFocusingVar x₁ xs δ ≤ 1 :=
    (div_le_one hv₁).mpr hv_le
  rw [← Real.div_rpow hv₂.le hv₁.le, ← Real.div_rpow hv₂.le hv₁.le]
  exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le hα

/-- **Focusing-power dynamic-range trade-off** (Section 6, line 225): under the same hypotheses,
increasing `α₁ ≤ α₂` increases the near-to-far variance ratio `(σ²(x₁; xs) / σ²(x₂; xs))^α`,
widening the eigenvalue spread of `Σ_q^α`. -/
theorem poweredSourceFocusingVar_dynamicRange_le {d : Type*} [Fintype d]
    {x₁ x₂ : EuclideanSpace ℝ d} (xs : EuclideanSpace ℝ d) {δ : ℝ} (hδ : δ ≠ 0)
    (hdist : ‖x₁ - xs‖ ≤ ‖x₂ - xs‖) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    (sourceFocusingVar x₁ xs δ) ^ α₁ / (sourceFocusingVar x₂ xs δ) ^ α₁ ≤
      (sourceFocusingVar x₁ xs δ) ^ α₂ / (sourceFocusingVar x₂ xs δ) ^ α₂ := by
  have hv₁ : 0 < sourceFocusingVar x₁ xs δ := sourceFocusingVar_pos x₁ xs hδ
  have hv₂ : 0 < sourceFocusingVar x₂ xs δ := sourceFocusingVar_pos x₂ xs hδ
  have hv_le : sourceFocusingVar x₂ xs δ ≤ sourceFocusingVar x₁ xs δ :=
    sourceFocusingVar_le_of_dist_le xs hδ hdist
  have hr_ge : 1 ≤ sourceFocusingVar x₁ xs δ / sourceFocusingVar x₂ xs δ :=
    (one_le_div hv₂).mpr hv_le
  rw [← Real.div_rpow hv₁.le hv₂.le, ← Real.div_rpow hv₁.le hv₂.le]
  exact Real.rpow_le_rpow_of_exponent_le hr_ge hα

end SourceFocusing

/-! ### 3. End-to-end Algorithm 1 stochastic variable-projection gradient equivalence -/

section Algorithm1Gradient

private lemma toLp_mul_unit {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (X : Matrix n Unit ℝ) :
    WithLp.toLp 2 (fun i ↦ (M * X) i ()) =
      M.toEuclideanLin (WithLp.toLp 2 (fun j ↦ X j ())) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Over `ℝ`, the matrix-sketched stochastic Lagrangian `stochasticLagrangianMat` coincides
pointwise with `wriLagrangian` evaluated at the empirical source covariance `Z * Zᵀ`. -/
theorem stochasticLagrangianMat_eq_wriLagrangian {nd nu ι : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu] [Fintype ι]
    (Sd : Matrix nd nd ℝ) (R : Matrix nd nu ℝ) (A : Matrix nu nu ℝ)
    (d : EuclideanSpace ℝ nd) (q : EuclideanSpace ℝ nu)
    (y : EuclideanSpace ℝ nd) (Z : Matrix nu ι ℝ) :
    stochasticLagrangianMat Sd R A d q y Z =
      wriLagrangian Sd R A (Z * Zᵀ) d q y := by
  simp only [stochasticLagrangianMat_def, wriLagrangian_def, dualObjective_def]
  rfl

/-- **End-to-end stochastic variable-projection gradient equivalence for Algorithm 1**: for a
single source `q` and data `d`, the dual multiplier `y` and
augmented wavefield `ū` computed by `warianceAlgorithm1` satisfy:
(a) `y` is the exact optimal dual multiplier for covariance `Z * Zᵀ`;
(b) the sketched stochastic Lagrangian equals the sketched WRI objective;
(c) `A(m₀) ū` equals the augmented source `q + (Z * Zᵀ) F(m₀)ᵀ y`; and
(d) the gradient of `m ↦ L(m, y; Z)` at `m₀` equals `-J(m₀, A(m₀) ū)* y`. -/
theorem warianceAlgorithm1_grad_eq {nd nu ι : Type*}
    [Fintype nd] [DecidableEq nd] [Fintype nu] [DecidableEq nu]
    [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Sd : Matrix nd nd ℝ) (R : Matrix nd nu ℝ) {A : E → Matrix nu nu ℝ}
    {dA : E →L[ℝ] Matrix nu nu ℝ}
    (q : Matrix nu Unit ℝ) (d : Matrix nd Unit ℝ) (z : ι → EuclideanSpace ℝ nu)
    {m₀ : E} (hSd : Sd.PosDef) (hAf : HasFDerivAt A dA m₀) (hA : IsUnit (A m₀)) :
    let out := warianceAlgorithm1 Sd R (A m₀) q d z
    let qVec : EuclideanSpace ℝ nu := WithLp.toLp 2 (fun i ↦ q i ())
    let dVec : EuclideanSpace ℝ nd := WithLp.toLp 2 (fun i ↦ d i ())
    let yVec : EuclideanSpace ℝ nd := WithLp.toLp 2 (fun i ↦ out.y i ())
    let ubarVec : EuclideanSpace ℝ nu := WithLp.toLp 2 (fun i ↦ out.ubar i ())
    yVec = wriOptimalMultiplier Sd R (A m₀) (out.Z * out.Zᵀ) dVec qVec ∧
      stochasticLagrangianMat Sd R (A m₀) dVec qVec yVec out.Z =
        wriObjective Sd R (A m₀) (out.Z * out.Zᵀ) dVec qVec ∧
      (A m₀).toEuclideanLin ubarVec =
        augmentedSource R (A m₀) (out.Z * out.Zᵀ) qVec yVec ∧
      HasGradientAt (fun m ↦ stochasticLagrangianMat Sd R (A m) dVec qVec yVec out.Z)
        (-(forwardActionFDeriv R (A m₀) dA ((A m₀).toEuclideanLin ubarVec)).adjoint yVec)
        m₀ := by
  intro out qVec dVec yVec ubarVec
  have hSq : (out.Z * out.Zᵀ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose out.Z
  have hy_opt : yVec = wriOptimalMultiplier Sd R (A m₀) (out.Z * out.Zᵀ) dVec qVec := by
    have hy_mat := warianceAlgorithm1_y_eq hSd R (A m₀) q d z
    have hy_col : yVec =
        WithLp.toLp 2 (fun i ↦
          ((perturbedCov Sd R (A m₀) (out.Z * out.Zᴴ))⁻¹ * matDataResidual d R (A m₀) q) i ()) := by
      simp only [yVec]
      exact congrArg (fun M : Matrix nd Unit ℝ ↦ WithLp.toLp 2 (fun i ↦ M i ())) hy_mat
    rw [hy_col, toLp_mul_unit, matDataResidual_col, wriOptimalMultiplier_def,
      optimalMultiplier_def]
    rfl
  have hlag_obj :
      stochasticLagrangianMat Sd R (A m₀) dVec qVec yVec out.Z =
        wriObjective Sd R (A m₀) (out.Z * out.Zᵀ) dVec qVec := by
    rw [stochasticLagrangianMat_eq_wriLagrangian, hy_opt,
      wriLagrangian_optimalMultiplier Sd R (A m₀) (out.Z * out.Zᵀ) dVec qVec hSd hSq,
      ← wriObjective_def]
  have haug :
      (A m₀).toEuclideanLin ubarVec =
        augmentedSource R (A m₀) (out.Z * out.Zᵀ) qVec yVec := by
    have haug_mat := warianceAlgorithm1_aug_eq Sd R hA q d z
    have haug_col :
        WithLp.toLp 2 (fun i ↦ ((A m₀) * out.ubar) i ()) =
          WithLp.toLp 2 (fun i ↦
            (q + (out.Z * out.Zᴴ) * (forwardOp R (A m₀))ᴴ * out.y) i ()) :=
      congrArg (fun M : Matrix nu Unit ℝ ↦ WithLp.toLp 2 (fun i ↦ M i ())) haug_mat
    rw [toLp_mul_unit] at haug_col
    rw [haug_col, augmentedSource_def]
    have hrhs :
        WithLp.toLp 2 (fun i ↦
          (q + (out.Z * out.Zᴴ) * (forwardOp R (A m₀))ᴴ * out.y) i ()) =
        qVec + ((out.Z * out.Zᵀ) * (forwardOp R (A m₀))ᴴ).toEuclideanLin yVec := by
      have hsum :
          WithLp.toLp 2 (fun i ↦
            (q + (out.Z * out.Zᴴ) * (forwardOp R (A m₀))ᴴ * out.y) i ()) =
          qVec + WithLp.toLp 2 (fun i ↦
            (((out.Z * out.Zᵀ) * (forwardOp R (A m₀))ᴴ) * out.y) i ()) := by
        ext i
        rfl
      rw [hsum, toLp_mul_unit]
    rw [hrhs, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hgrad :
      HasGradientAt (fun m ↦ stochasticLagrangianMat Sd R (A m) dVec qVec yVec out.Z)
        (-(forwardActionFDeriv R (A m₀) dA ((A m₀).toEuclideanLin ubarVec)).adjoint yVec)
        m₀ := by
    have hfun : (fun m ↦ stochasticLagrangianMat Sd R (A m) dVec qVec yVec out.Z) =
        fun m ↦ wriLagrangian Sd R (A m) (out.Z * out.Zᵀ) dVec qVec yVec := by
      funext m
      exact stochasticLagrangianMat_eq_wriLagrangian Sd R (A m) dVec qVec yVec out.Z
    rw [hfun, haug]
    exact hasGradientAt_wriLagrangian_real Sd R (out.Z * out.Zᵀ) dVec qVec yVec hSd hSq hAf hA
  exact ⟨hy_opt, hlag_obj, haug, hgrad⟩

end Algorithm1Gradient

/-! ### 4. Concrete non-degenerate Helmholtz WRI & WaRIance witness -/

section Witness

/-- **Joint satisfiability witness for WRI and WaRIance**: an explicit non-degenerate 2-point
1D-grid Helmholtz configuration with source-focusing covariance `Σ_q = diag(1, 1/2)`,
invertible wave operator `A = diag(2, 3)`, non-diagonal receiver restriction
`R = [[1, 1], [0, 1]]`, data covariance `Σ_d = diag(1, 2)`, nonzero data residual, coupled
perturbed data covariance (`Σ̃_d(m)_{0,1} = 1/18 ≠ 0`), dual saddle-point attainment, and
Algorithm 1 Woodbury multiplier equivalence. -/
theorem exists_nontrivial_helmholtz_wariance_witness :
    ∃ (grid : Fin 2 → EuclideanSpace ℝ (Fin 1)) (xs : EuclideanSpace ℝ (Fin 1)) (δ : ℝ)
      (Sd : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ) (Sq : Matrix (Fin 2) (Fin 2) ℝ)
      (d : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2))
      (z : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (Fin 2) ∧
        Sq = sourceFocusingCov grid xs δ ∧
        Sd.PosDef ∧
        Sq.PosDef ∧
        IsUnit A ∧
        (perturbedCov Sd R A Sq).PosDef ∧
        perturbedCov Sd R A Sq 0 1 ≠ 0 ∧
        0 < wriObjective Sd R A Sq d q ∧
        wriObjective Sd R A Sq ((forwardOp R A).toEuclideanLin q) q = 0 ∧
        wriLagrangian Sd R A Sq d q (wriOptimalMultiplier Sd R A Sq d q) =
          wriObjective Sd R A Sq d q ∧
        (warianceAlgorithm1 Sd R A (Matrix.col fun _ : Unit ↦ q.ofLp)
            (Matrix.col fun _ : Unit ↦ d.ofLp) z).y =
          (perturbedCov Sd R A
            ((warianceAlgorithm1 Sd R A (Matrix.col fun _ : Unit ↦ q.ofLp)
                (Matrix.col fun _ : Unit ↦ d.ofLp) z).Z *
              (warianceAlgorithm1 Sd R A (Matrix.col fun _ : Unit ↦ q.ofLp)
                (Matrix.col fun _ : Unit ↦ d.ofLp) z).Zᴴ))⁻¹ *
            matDataResidual (Matrix.col fun _ : Unit ↦ d.ofLp) R A
              (Matrix.col fun _ : Unit ↦ q.ofLp) := by
  let grid : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![0, EuclideanSpace.single 0 (1 : ℝ)]
  let xs : EuclideanSpace ℝ (Fin 1) := 0
  let δ : ℝ := 1
  let Sd : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of !![(1 : ℝ), 1; 0, 1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let Sq : Matrix (Fin 2) (Fin 2) ℝ := sourceFocusingCov grid xs δ
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let z : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
  have hSd : Sd.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [Sd]
  have hSq : Sq.PosDef := sourceFocusingCov_posDef grid xs one_ne_zero
  have hA_det : A.det = 6 := by
    simp only [A, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, hA_det]
    norm_num
  have hA_inv : A⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), 1 / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hSq_eval : Sq = Matrix.diagonal ![(1 : ℝ), 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sq, sourceFocusingCov_apply, sourceFocusingVar_def, grid, xs, δ]; norm_num
  have hpcov_pd : (perturbedCov Sd R A Sq).PosDef :=
    perturbedCov_posDef Sd R A Sq hSd hSq.posSemidef
  have hR : ∀ i j, R i j = !![(1 : ℝ), 1; 0, 1] i j := fun _ _ ↦ rfl
  have hpcov_01 : perturbedCov Sd R A Sq 0 1 ≠ 0 := by
    have hval : perturbedCov Sd R A Sq 0 1 = 1 / 18 := by
      simp only [perturbedCov_def, forwardOp_def, hA_inv, hSq_eval, hR, Sd, Matrix.add_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    rw [hval]
    norm_num
  have hres_ne : dataResidual d R A q ≠ 0 := by
    intro hzero
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hzero
    simp only [dataResidual_def, forwardOp_def, hA_inv, hR, d, q, WithLp.ofLp_sub, Pi.sub_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply, dotProduct,
      Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, WithLp.ofLp_zero, Pi.zero_apply] at h1
    norm_num at h1
  have hobj_pos : 0 < wriObjective Sd R A Sq d q := by
    rw [wriObjective_def]
    exact mul_pos (by norm_num) (weightedNormSq_pos hpcov_pd hres_ne)
  have hobj_zero : wriObjective Sd R A Sq ((forwardOp R A).toEuclideanLin q) q = 0 := by
    rw [wriObjective_eq_zero_iff hSd hSq.posSemidef, dataResidual_def, sub_self]
  have hlag_att :
      wriLagrangian Sd R A Sq d q (wriOptimalMultiplier Sd R A Sq d q) =
        wriObjective Sd R A Sq d q := by
    rw [wriLagrangian_optimalMultiplier Sd R A Sq d q hSd hSq.posSemidef, ← wriObjective_def]
  have hy_alg :=
    warianceAlgorithm1_y_eq hSd R A (Matrix.col fun _ : Unit ↦ q.ofLp)
      (Matrix.col fun _ : Unit ↦ d.ofLp) z
  exact ⟨grid, xs, δ, Sd, R, A, Sq, d, q, z, inferInstance, rfl, hSd, hSq, hA, hpcov_pd,
    hpcov_01, hobj_pos, hobj_zero, hlag_att, hy_alg⟩

end Witness

end Papers.arxiv_2112_10550
