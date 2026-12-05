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

public import Papers.arxiv_2102_12016.IterationSets

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Shared Helpers for RSDFO Errata Counterexamples (`arXiv:2102.12016`)

Shared quadratic objective `quadObj`, rank-1 coordinate subspace `unitCol`, 1D reduced quadratic
model and Cauchy-point helpers, literal criticality step helper, and admissible parameter instance
`errataParams1` used across the RSDFO algorithm and concentration errata counterexamples.

## Main declarations

- `quadObj`, `quadObj_def`, `quadObj_zero`, `quadObj_smul_single`, `quadObj_hasGradientAt`,
  `quadObj_gradient`, `quadObj_isSmoothObjective`, `quadObj_add_unitCol`
- `unitCol`, `unitCol_def`, `unitCol_toEuclideanLin`, `unitCol_transpose_toEuclideanLin`,
  `norm_unitCol_transpose_toEuclideanLin`, `norm_unitCol_le_one`
- `fin_one_norm_eq`, `fin_one_smul_one_isSymm`, `norm_fin_one_smul_one_le`, `single_model_eval`,
  `single_model_grad`, `isQFullyLinear_quadObj_unitCol_one_of_le`,
  `not_isQFullyLinear_quadObj_unitCol_of_gt`, `isWellAligned_quadObj_unitCol_iff`,
  `cauchyPoint_fin_one_smul_one_le`, `cauchyPoint_fin_one_smul_one_lt`,
  `isLiteralRSDFOStep_crit_zero`
- `errataParams1`, `errataParams1_γmax`, `errataParams1_γmin`, `errataParams1_admissible`, and
  `errataParams1_*` field accessors

## Source correspondence

- `dfbgn.tex` (`arXiv:2102.12016`), supporting ``,
  ``, and `` counterexamples.

## Formalization Notes

Shared genuine-carrier helper constructions and API for the errata counterexample modules.
-/

open scoped Gradient InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

section SharedHelpers

public section

/-- Standard Euclidean quadratic test objective `y ↦ (1 / 2) * ‖y‖ ^ 2` on `ℝⁿ`. -/
noncomputable def quadObj (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖y‖ ^ 2

theorem quadObj_def (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    quadObj n y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
  dsimp [quadObj]

@[simp]
theorem quadObj_zero (n : ℕ) : quadObj n 0 = 0 := by
  simp [quadObj_def]

/-- Evaluation of `quadObj` along a scaled standard basis vector. -/
theorem quadObj_smul_single (n : ℕ) (i : Fin n) (t : ℝ) :
    quadObj n (t • EuclideanSpace.single i 1) = (1 / 2 : ℝ) * t ^ 2 := by
  simp [quadObj_def, norm_smul, PiLp.norm_single]

/-- Exact gradient of `quadObj n` at `y` is `y`. -/
theorem quadObj_hasGradientAt (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadObj n) y y := by
  have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin n)) 1 0 y
  have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0) = quadObj n := by
    ext z; simp [quadObj]
  rwa [hfun, one_smul] at h

/-- Gradient value `∇ (quadObj n) y = y`. -/
theorem quadObj_gradient (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    gradient (quadObj n) y = y :=
  (quadObj_hasGradientAt n y).gradient

/-- Smoothness witness `IsSmoothObjective (quadObj n) x₀ Δmax 0 1`. -/
theorem quadObj_isSmoothObjective (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (Δmax : ℝ) :
    IsSmoothObjective (quadObj n) x₀ Δmax 0 1 := by
  rw [isSmoothObjective_iff]
  have hdiff : Differentiable ℝ (quadObj n) := fun y ↦ (quadObj_hasGradientAt n y).differentiableAt
  have hgrad : gradient (quadObj n) = id := funext (quadObj_gradient n)
  have hcd : ContDiff ℝ 1 (quadObj n) := by
    change ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
    have hnorm : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) := by
      have h0 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ⟪p.1, p.2⟫_ℝ) := contDiff_inner
      simpa only [Function.comp_def, id_eq, real_inner_self_eq_norm_sq] using
        h0.comp (contDiff_id.prodMk contDiff_id)
    exact contDiff_const.mul hnorm
  have hlip : LipschitzOnWith (Real.toNNReal 1) (gradient (quadObj n))
      (extendedLevelSet (quadObj n) x₀ Δmax) := by
    rw [hgrad, Real.toNNReal_one]; exact LipschitzWith.id.lipschitzOnWith
  exact ⟨fun y ↦ by simp only [quadObj]; positivity, hdiff, hcd, zero_lt_one, hlip⟩

/-- `n × 1` subspace matrix projecting onto the `i₀`-th standard coordinate. -/
def unitCol (n : ℕ) (i₀ : Fin n) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = i₀ then 1 else 0

theorem unitCol_def (n : ℕ) (i₀ : Fin n) :
    unitCol n i₀ = Matrix.of fun i _ ↦ if i = i₀ then 1 else 0 := by
  dsimp [unitCol]

/-- Action of `unitCol n i₀` on `s ∈ ℝ¹` as `s₀ • e_{i₀}`. -/
theorem unitCol_toEuclideanLin (n : ℕ) (i₀ : Fin n) (s : EuclideanSpace ℝ (Fin 1)) :
    (unitCol n i₀).toEuclideanLin s = s.ofLp 0 • EuclideanSpace.single i₀ (1 : ℝ) := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, unitCol,
    Matrix.of_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  split_ifs <;> simp

/-- Transpose action `(unitCol n i₀)ᵀ y = (y_{i₀}) • e₀` in `ℝ¹`. -/
theorem unitCol_transpose_toEuclideanLin (n : ℕ) (i₀ : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    (unitCol n i₀).transpose.toEuclideanLin y = EuclideanSpace.single 0 (y.ofLp i₀) := by
  ext j; fin_cases j
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, unitCol]

/-- Norm of the projected vector `(unitCol n i₀)ᵀ y`. -/
theorem norm_unitCol_transpose_toEuclideanLin (n : ℕ) (i₀ : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖(unitCol n i₀).transpose.toEuclideanLin y‖ = |y.ofLp i₀| := by
  rw [unitCol_transpose_toEuclideanLin, PiLp.norm_single, Real.norm_eq_abs]

/-- Operator 2-norm of `unitCol n i₀` is at most `1`. -/
theorem norm_unitCol_le_one (n : ℕ) (i₀ : Fin n) : ‖unitCol n i₀‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ ?_
  change ‖(unitCol n i₀).toEuclideanLin s‖ ≤ 1 * ‖s‖
  rw [unitCol_toEuclideanLin, norm_smul, PiLp.norm_single, norm_one, mul_one,
    one_mul, Real.norm_eq_abs, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs, Real.sqrt_sq_eq_abs]

/-- Expansion of `quadObj n` along a `unitCol n i₀` step. -/
theorem quadObj_add_unitCol (n : ℕ) (i₀ : Fin n) (x : EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin 1)) :
    quadObj n (x + (unitCol n i₀).toEuclideanLin s) =
      quadObj n x + x.ofLp i₀ * s.ofLp 0 + (1 / 2 : ℝ) * (s.ofLp 0) ^ 2 := by
  rw [quadObj, quadObj, unitCol_toEuclideanLin, norm_add_sq_real, norm_smul,
    PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial]
  ring

/-- Euclidean norm on `ℝ¹` equals `|s₀|`. -/
theorem fin_one_norm_eq (s : EuclideanSpace ℝ (Fin 1)) : ‖s‖ = |s.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Scalar multiple of the `1 × 1` identity matrix is symmetric. -/
theorem fin_one_smul_one_isSymm (h : ℝ) :
    (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsSymm := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Operator 2-norm bound for a `1 × 1` scalar matrix `h • 1`. -/
theorem norm_fin_one_smul_one_le (h : ℝ) :
    ‖h • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ |h| :=
  (norm_smul h (1 : Matrix (Fin 1) (Fin 1) ℝ)).trans_le (by
    rw [Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (abs_nonneg h)).trans_eq (mul_one _))

/-- Evaluation formula for a 1D reduced quadratic model. -/
theorem single_model_eval (c g h : ℝ) (s : EuclideanSpace ℝ (Fin 1)) :
    ({ constVal := c, gradHat := EuclideanSpace.single 0 g,
       hessHat := h • (1 : Matrix (Fin 1) (Fin 1) ℝ) } : ReducedQuadModel 1).eval s =
      c + g * s.ofLp 0 + (1 / 2 : ℝ) * h * (s.ofLp 0) ^ 2 := by
  rw [ReducedQuadModel.eval_def, EuclideanSpace.inner_single_left, conj_trivial]
  have hlin : (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin s = h • s := by
    ext i; fin_cases i; simp
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, fin_one_norm_eq, sq_abs]; ring

/-- Gradient formula for a 1D reduced quadratic model. -/
theorem single_model_grad (c g h : ℝ) (s : EuclideanSpace ℝ (Fin 1)) :
    ({ constVal := c, gradHat := EuclideanSpace.single 0 g,
       hessHat := h • (1 : Matrix (Fin 1) (Fin 1) ℝ) } : ReducedQuadModel 1).gradHat +
        (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin s =
      EuclideanSpace.single 0 (g + h * s.ofLp 0) := by
  ext i; fin_cases i; simp

/-- Sufficient condition for `unitCol n i₀`-full linearity of the unit-Hessian 1D model. -/
theorem isQFullyLinear_quadObj_unitCol_one_of_le (n : ℕ) (i₀ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) {Δ κef κeg g : ℝ} (_hΔ : 0 ≤ Δ)
    (h1 : |x.ofLp i₀ - g| ≤ κef * Δ) (h2 : |x.ofLp i₀ - g| ≤ κeg * Δ) :
    IsQFullyLinear (quadObj n) (unitCol n i₀) x Δ κef κeg
      { constVal := quadObj n x, gradHat := EuclideanSpace.single 0 g,
        hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) } := by
  rw [isQFullyLinear_iff]; intro s hs; rw [fin_one_norm_eq] at hs
  have hcoord : (x + (unitCol n i₀).toEuclideanLin s).ofLp i₀ = x.ofLp i₀ + s.ofLp 0 := by
    simp [unitCol_toEuclideanLin]
  rw [quadObj_add_unitCol, single_model_eval, quadObj_gradient,
    unitCol_transpose_toEuclideanLin, hcoord, single_model_grad]
  refine ⟨?_, ?_⟩
  · have hdiff : quadObj n x + x.ofLp i₀ * s.ofLp 0 + (1 / 2 : ℝ) * (s.ofLp 0) ^ 2 -
        (quadObj n x + g * s.ofLp 0 + (1 / 2 : ℝ) * 1 * (s.ofLp 0) ^ 2) =
        (x.ofLp i₀ - g) * s.ofLp 0 := by ring
    rw [hdiff, abs_mul]
    exact (mul_le_mul h1 hs (abs_nonneg _) ((abs_nonneg _).trans h1)).trans_eq (by ring)
  · have hvec : EuclideanSpace.single (0 : Fin 1) (x.ofLp i₀ + s.ofLp 0) -
        EuclideanSpace.single 0 (g + 1 * s.ofLp 0) =
        EuclideanSpace.single 0 (x.ofLp i₀ - g) := by
      ext i; fin_cases i; simp
    rw [hvec, PiLp.norm_single, Real.norm_eq_abs]; exact h2

/-- Refutation of `Q`-full linearity when the projected gradient error exceeds `κeg * Δ`. -/
theorem not_isQFullyLinear_quadObj_unitCol_of_gt (n : ℕ) (i₀ : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) {Δ κef κeg g h : ℝ} (hΔ : 0 ≤ Δ)
    (hgt : κeg * Δ < |x.ofLp i₀ - g|) :
    ¬ IsQFullyLinear (quadObj n) (unitCol n i₀) x Δ κef κeg
      { constVal := quadObj n x, gradHat := EuclideanSpace.single 0 g,
        hessHat := h • (1 : Matrix (Fin 1) (Fin 1) ℝ) } := by
  intro hlin
  have hg := hlin.norm_transpose_grad_sub_gradHat_le hΔ
  rw [quadObj_gradient, unitCol_transpose_toEuclideanLin] at hg
  have hvec : EuclideanSpace.single (0 : Fin 1) (x.ofLp i₀) - EuclideanSpace.single 0 g =
      EuclideanSpace.single 0 (x.ofLp i₀ - g) := by ext i; fin_cases i; simp
  rw [hvec, PiLp.norm_single, Real.norm_eq_abs] at hg; linarith

/-- Characterization of `IsWellAligned` for `quadObj n` and coordinate subspace `unitCol n i₀`. -/
theorem isWellAligned_quadObj_unitCol_iff (n : ℕ) (i₀ : Fin n) (αQ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsWellAligned αQ (quadObj n) (unitCol n i₀) x ↔ αQ * ‖x‖ ≤ |x.ofLp i₀| := by
  rw [isWellAligned_iff, quadObj_gradient, norm_unitCol_transpose_toEuclideanLin]

end

private lemma fin_one_curv_eq {g : ℝ} (h : ℝ) (hg : g ≠ 0) :
    EuclideanSpace.single (0 : Fin 1) g ≠ 0 ∧ ‖EuclideanSpace.single (0 : Fin 1) g‖ = |g| ∧
      ⟪EuclideanSpace.single (0 : Fin 1) g,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
          (EuclideanSpace.single 0 g)⟫_ℝ = h * g ^ 2 := by
  have hne : EuclideanSpace.single (0 : Fin 1) g ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h0
    simp [hg] at this
  have hlin : (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin
      (EuclideanSpace.single 0 g) = EuclideanSpace.single 0 (h * g) := by ext i; fin_cases i; simp
  have hcurv : ⟪EuclideanSpace.single (0 : Fin 1) g,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (EuclideanSpace.single 0 g)⟫_ℝ = h * g ^ 2 := by
    rw [Matrix.toEuclideanCLM_apply, hlin, EuclideanSpace.inner_single_left, conj_trivial,
      PiLp.single_apply]
    simp; ring
  exact ⟨hne, by simp [PiLp.norm_single, Real.norm_eq_abs], hcurv⟩

public section

/-- Closed form of the 1D Cauchy point in the interior regime `g ≤ Δ * h`. -/
theorem cauchyPoint_fin_one_smul_one_le {g h Δ : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hΔ : 0 < Δ) (hle : g ≤ Δ * h) :
    Optimization.cauchyPoint
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (EuclideanSpace.single 0 g) Δ = EuclideanSpace.single 0 (-(g / h)) := by
  obtain ⟨hne, hnorm, hcurv_eq⟩ := fin_one_curv_eq h hg.ne'
  rw [abs_of_pos hg] at hnorm
  have hcurv : ‖EuclideanSpace.single (0 : Fin 1) g‖ ^ 3 ≤
      Δ * ⟪EuclideanSpace.single (0 : Fin 1) g,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
          (EuclideanSpace.single 0 g)⟫_ℝ := by
    rw [hnorm, hcurv_eq]; nlinarith [sq_nonneg g]
  rw [Optimization.cauchyPoint_of_le hΔ hne hcurv, hnorm, hcurv_eq]
  ext i; fin_cases i; simp; field_simp [hh.ne', hg.ne']

/-- Closed form of the 1D Cauchy point in the boundary regime `Δ * h < g`. -/
theorem cauchyPoint_fin_one_smul_one_lt {g h Δ : ℝ} (hg : 0 < g) (hΔ : 0 < Δ)
    (hlt : Δ * h < g) :
    Optimization.cauchyPoint
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (EuclideanSpace.single 0 g) Δ = EuclideanSpace.single 0 (-Δ) := by
  obtain ⟨hne, hnorm, hcurv_eq⟩ := fin_one_curv_eq h hg.ne'
  rw [abs_of_pos hg] at hnorm
  have hcurv : Δ * ⟪EuclideanSpace.single (0 : Fin 1) g,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (h • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
          (EuclideanSpace.single 0 g)⟫_ℝ <
      ‖EuclideanSpace.single (0 : Fin 1) g‖ ^ 3 := by
    rw [hnorm, hcurv_eq]
    have hm : Δ * h * g ^ 2 < g * g ^ 2 := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hg)
    rw [mul_assoc] at hm; exact lt_of_lt_of_eq hm (by ring)
  rw [Optimization.cauchyPoint_of_lt hΔ hne hcurv, hnorm]
  ext i; fin_cases i; simp; field_simp [hg.ne']

/-- Literal RSDFO criticality transition at a zero-projected-gradient coordinate state. -/
theorem isLiteralRSDFOStep_crit_zero {n : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    (i₀ : Fin n) {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} (hΔ : 0 < Δ) (hx0 : x.ofLp i₀ = 0)
    {cm : Bool} {stNext : RSDFOState n 1}
    (hxNext : stNext.x = x) (hΔNext : stNext.Δ = P.γC * Δ) (hcmNext : stNext.checkModel = true)
    (hQNext : stNext.Q = unitCol n i₀) :
    let st : RSDFOState n 1 :=
      { x := x, Δ := Δ, checkModel := cm, Q := unitCol n i₀,
        mHat := { constVal := quadObj n x, gradHat := 0,
                  hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
        sHat := 0 }
    IsLiteralRSDFOStep P (quadObj n) st stNext ∧
      IsQFullyLinear (quadObj n) st.Q st.x st.Δ P.κef P.κeg st.mHat := by
  intro st
  have hs0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by ext i; simp
  have hlin0 := isQFullyLinear_quadObj_unitCol_one_of_le n i₀ x hΔ.le
    (by rw [hx0, sub_zero, abs_zero]; exact mul_nonneg hP.κef_pos.le hΔ.le)
    (by rw [hx0, sub_zero, abs_zero]; exact mul_nonneg hP.κeg_nonneg hΔ.le)
  have hlin : IsQFullyLinear (quadObj n) st.Q st.x st.Δ P.κef P.κeg st.mHat := by
    rw [hs0] at hlin0; exact hlin0
  have hcrit : IsCriticalityCondition P st.mHat st.Δ
      (IsQFullyLinear (quadObj n) st.Q st.x st.Δ P.κef P.κeg st.mHat) := by
    rw [isCriticalityCondition_iff]
    exact ⟨by simpa [st] using hP.εC_pos,
      Or.inl (by simpa [st] using mul_pos (inv_pos.mpr hP.μ_pos) hΔ)⟩
  have hcauchy : IsCauchyStep P st.mHat st.Δ st.sHat := by
    rw [isCauchyStep_iff]; exact ⟨by simpa [st] using hΔ.le, by simp [st]⟩
  rw [isLiteralRSDFOStep_def]
  exact ⟨⟨by simp [st], fin_one_smul_one_isSymm 1,
    by simpa [st] using (norm_fin_one_smul_one_le 1).trans (by rw [abs_one]; exact hP.one_le_κH),
    hcauchy, fun _ ↦ hlin, fun _ ↦ hQNext, fun _ ↦ ⟨hxNext, hΔNext, hcmNext⟩,
    fun hc ↦ absurd hcrit hc, fun hc ↦ absurd hcrit hc⟩, hlin⟩

/-- Admissible `RSDFOParams` witness shared by criticality-chain and Chernoff counterexamples. -/
noncomputable def errataParams1 : RSDFOParams where
  Δ₀ := 1; Δmax := 10; γdec := 1 / 2; γinc := 64; γincBar := 64; εC := 1; μ := 1; γC := 1 / 2
  βF := 1 / 4; γF := 1 / 2; η₁ := 1 / 4; η₂ := 3 / 4; κef := 1; κeg := 1; κH := 1
  c₁ := 1 / 2; αQ := 1 / 2

@[simp] theorem errataParams1_Δ₀ : errataParams1.Δ₀ = 1 := by dsimp [errataParams1]
@[simp] theorem errataParams1_Δmax : errataParams1.Δmax = 10 := by dsimp [errataParams1]
@[simp] theorem errataParams1_γdec : errataParams1.γdec = 1 / 2 := by dsimp [errataParams1]
@[simp] theorem errataParams1_γinc : errataParams1.γinc = 64 := by dsimp [errataParams1]
@[simp] theorem errataParams1_γincBar : errataParams1.γincBar = 64 := by dsimp [errataParams1]
@[simp] theorem errataParams1_εC : errataParams1.εC = 1 := by dsimp [errataParams1]
@[simp] theorem errataParams1_μ : errataParams1.μ = 1 := by dsimp [errataParams1]
@[simp] theorem errataParams1_γC : errataParams1.γC = 1 / 2 := by dsimp [errataParams1]
@[simp] theorem errataParams1_βF : errataParams1.βF = 1 / 4 := by dsimp [errataParams1]
@[simp] theorem errataParams1_γF : errataParams1.γF = 1 / 2 := by dsimp [errataParams1]
@[simp] theorem errataParams1_η₁ : errataParams1.η₁ = 1 / 4 := by dsimp [errataParams1]
@[simp] theorem errataParams1_η₂ : errataParams1.η₂ = 3 / 4 := by dsimp [errataParams1]
@[simp] theorem errataParams1_κef : errataParams1.κef = 1 := by dsimp [errataParams1]
@[simp] theorem errataParams1_κeg : errataParams1.κeg = 1 := by dsimp [errataParams1]
@[simp] theorem errataParams1_κH : errataParams1.κH = 1 := by dsimp [errataParams1]
@[simp] theorem errataParams1_c₁ : errataParams1.c₁ = 1 / 2 := by dsimp [errataParams1]
@[simp] theorem errataParams1_αQ : errataParams1.αQ = 1 / 2 := by dsimp [errataParams1]

/-- Value of `errataParams1.γmax`. -/
theorem errataParams1_γmax : errataParams1.γmax = 1 / 2 := by
  rw [RSDFOParams.γmax_def]; norm_num [errataParams1]

/-- Value of `errataParams1.γmin`. -/
theorem errataParams1_γmin : errataParams1.γmin = 1 / 4 := by
  rw [RSDFOParams.γmin_def]; norm_num [errataParams1]

/-- Admissibility and complexity-parameter side conditions for `errataParams1`. -/
theorem errataParams1_admissible :
    errataParams1.IsAdmissible ∧ errataParams1.βF ≤ c2Const errataParams1 ∧
      (errataParams1.γmin ^ 2)⁻¹ < errataParams1.γinc := by
  have hadm : errataParams1.IsAdmissible := by
    rw [RSDFOParams.isAdmissible_iff]; norm_num [errataParams1]
  have hβ : errataParams1.βF ≤ c2Const errataParams1 := by
    rw [c2Const_eq_sqrt_sub_one hadm.c₁_pos.le]
    have hsq : (5 / 4 : ℝ) ≤ Real.sqrt (1 + 2 * errataParams1.c₁) :=
      Real.le_sqrt_of_sq_le (by norm_num [errataParams1])
    change (1 / 4 : ℝ) ≤ Real.sqrt (1 + 2 * errataParams1.c₁) - 1; linarith
  exact ⟨hadm, hβ, by rw [errataParams1_γmin]; norm_num [errataParams1]⟩

end

end SharedHelpers

end Papers.arxiv_2102_12016
