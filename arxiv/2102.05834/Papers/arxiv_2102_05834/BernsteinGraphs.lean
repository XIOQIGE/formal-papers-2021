module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Ashok Kumar,
   Bankteshwar Tiwari, "On minimal surfaces immersed in three dimensional Kropina Minkowski
   space", arXiv:2102.05834, https://arxiv.org/abs/2102.05834. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05834.MinimalGraphs
public import Papers.arxiv_2102_05834.RevolutionClassification
public import PaperLib.Geometry.MeanCurvatureBernstein.MeanCurvatureType
public import PaperLib.Geometry.MeanCurvatureBernstein.SimonBernstein

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 4 Bernstein Analysis, Literal Theorem 1.2 Refutations, and Repaired Entire Theorems

Formalizes the Section 4 mean-curvature-type PDE analysis of Gangopadhyay--Kumar--Tiwari for
minimal graphs in three-dimensional Kropina Minkowski space, refutes the two ellipticity claims in
Section 4 Cases 1--2 and the literal statement of Theorem 1.2 on proper domains `U ⊂ ℝ²`, and
proves the sharp repaired entire Bernstein theorems on `ℝ²`:

- **Section 4 Cases 1--2 refutations**: the piecewise coefficient matrix `kropinaPaperCoeffMatrix`
  is rank-one degenerate (not positive definite) at `W² = 3`, and its quadratic form is unbounded
  relative to `invGraphMetricForm` as `W² → 3⁺`.
- **Clamped mean-curvature-type coefficients**: for every `m > 3`, `kropinaClampedMatrix m` is a
  global `(2 + 12 / (m - 3))`-mean-curvature-type coefficient family whose operator agrees with
  `kropinaGraphPDELHS` (up to `(W² - 1)(W² - 3)`) wherever `W² ≥ m`.
- **Radial graph bridge & proper-domain refutations of literal Theorem 1.2**: computes the gradient,
  Hessian, and `kropinaGraphPDELHS` of `radialGraphFun h x = h ‖x‖`, and constructs both a cone
  counterexample (`|∇ f|² = 2`) and a smooth non-conical radial minimal graph with strictly steep
  gradient (`|∇ f|² > 3`) on connected convex open balls `U ⊂ ℝ² \ {0}`.
- **Sharp repaired entire Bernstein theorems on `ℝ²`**: every global `C²` Shen-minimal graph on
  `ℝ²` satisfying either a uniform strict gradient bound `‖∇ f x‖² ≥ m > 2` (via Leon Simon's
  mean-curvature-type Bernstein theorem) or the boundary condition `‖∇ f x‖² = 2` (via Remark 4.1)
  is affine, together with a standing-hypothesis non-vacuity witness.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Matrix FinslerGeometry TauCeti
open scoped Topology ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2102_05834

/-! ### 1. Section 4 Piecewise Coefficient Matrix and Case 1 / Case 2 Disproofs -/

section PaperCoeffDisproofs

/-- The piecewise coefficient matrix `a_{εη}` introduced in Section 4 (`eqn3.1`) of the source
paper: for `W² = 1 + ‖p‖² > 3` it is the rank-one perturbation
`g⁻¹(p) + (2 (W² + 3) / ((W² - 1)(W² - 3))) (p / √W²)(p / √W²)ᵀ`, and for `W² ≤ 3` (in
particular `W² = 3`) it is `(W² + 3) (p_ε p_η / W²)`. -/
noncomputable def kropinaPaperCoeffMatrix (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let W2 := 1 + ‖p‖ ^ 2
  if 3 < W2 then
    invGraphMetricRankOnePerturb p
      (2 * (W2 + 3) / ((W2 - 1) * (W2 - 3))) ((1 / Real.sqrt W2) • p)
  else
    Matrix.of fun i j ↦ (W2 + 3) * (p i * p j / W2)

/-- Definitional formula for `kropinaPaperCoeffMatrix`. -/
theorem kropinaPaperCoeffMatrix_def :
    kropinaPaperCoeffMatrix = fun p ↦
      let W2 := 1 + ‖p‖ ^ 2
      if 3 < W2 then
        invGraphMetricRankOnePerturb p
          (2 * (W2 + 3) / ((W2 - 1) * (W2 - 3))) ((1 / Real.sqrt W2) • p)
      else
        Matrix.of fun i j ↦ (W2 + 3) * (p i * p j / W2) := by rfl

/-- Entrywise evaluation of `kropinaPaperCoeffMatrix`. -/
@[simp, grind =]
theorem kropinaPaperCoeffMatrix_apply (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    kropinaPaperCoeffMatrix p i j =
      if 3 < 1 + ‖p‖ ^ 2 then
        (if i = j then (1 : ℝ) else 0) - p i * p j / (1 + ‖p‖ ^ 2) +
          2 * (1 + ‖p‖ ^ 2 + 3) / ((1 + ‖p‖ ^ 2 - 1) * (1 + ‖p‖ ^ 2 - 3)) *
            ((1 / Real.sqrt (1 + ‖p‖ ^ 2) * p i) * (1 / Real.sqrt (1 + ‖p‖ ^ 2) * p j))
      else
        (1 + ‖p‖ ^ 2 + 3) * (p i * p j / (1 + ‖p‖ ^ 2)) := by
  change (if 3 < 1 + ‖p‖ ^ 2 then
      invGraphMetricRankOnePerturb p
        (2 * (1 + ‖p‖ ^ 2 + 3) / ((1 + ‖p‖ ^ 2 - 1) * (1 + ‖p‖ ^ 2 - 3)))
        ((1 / Real.sqrt (1 + ‖p‖ ^ 2)) • p)
    else
      Matrix.of fun i j ↦ (1 + ‖p‖ ^ 2 + 3) * (p i * p j / (1 + ‖p‖ ^ 2))) i j = _
  by_cases h : 3 < 1 + ‖p‖ ^ 2
  · simp [h, invGraphMetricRankOnePerturb_apply, invGraphMetricMatrix_apply]
  · simp [h]

private lemma norm_sq_toLp_fin2 (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_toLp_fin2 (a b c d : ℝ) :
    ⟪(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)),
      (WithLp.toLp 2 ![c, d] : EuclideanSpace ℝ (Fin 2))⟫ = a * c + b * d := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- **Refutation of Section 4 Case 1.** At `p₀ = (√2, 0)` (where `W² = 1 + ‖p₀‖² = 3`) and
`ξ₀ = (0, 1) ≠ 0`, the paper's coefficient matrix `kropinaPaperCoeffMatrix p₀` vanishes on `ξ₀`
while `invGraphMetricForm p₀ ξ₀ = 1`. Consequently `kropinaPaperCoeffMatrix p₀` is not positive
definite and `kropinaPaperCoeffMatrix` is not of mean curvature type for any constant `C : ℝ`. -/
theorem refute_sec4_case1_ellipticity_at_W2_eq_3 :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2, 0]
    let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    1 + ‖p₀‖ ^ 2 = 3 ∧ ξ₀ ≠ 0 ∧
    (∑ i : Fin 2, ∑ j : Fin 2, kropinaPaperCoeffMatrix p₀ i j * ξ₀ i * ξ₀ j) = 0 ∧
    invGraphMetricForm p₀ ξ₀ = 1 ∧
    ¬ (kropinaPaperCoeffMatrix p₀).PosDef ∧
    ∀ C : ℝ, ¬ IsMeanCurvatureTypeCoeffs C (fun _ _ q ↦ kropinaPaperCoeffMatrix q) := by
  dsimp only
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2, 0]
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp₀_sq : ‖p₀‖ ^ 2 = 2 := by
    rw [norm_sq_toLp_fin2, Real.sq_sqrt (by norm_num)]
    norm_num
  have hW2 : 1 + ‖p₀‖ ^ 2 = 3 := by linarith
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    norm_num [ξ₀] at h1
  have hquad :
      (∑ i : Fin 2, ∑ j : Fin 2, kropinaPaperCoeffMatrix p₀ i j * ξ₀ i * ξ₀ j) = 0 := by
    simp [Fin.sum_univ_two, kropinaPaperCoeffMatrix_apply, hW2, p₀, ξ₀]
  have hform : invGraphMetricForm p₀ ξ₀ = 1 := by
    rw [invGraphMetricForm_apply, hW2, norm_sq_toLp_fin2, inner_toLp_fin2]
    norm_num
  have hnot_pd : ¬ (kropinaPaperCoeffMatrix p₀).PosDef := by
    intro hpd
    have hv_ne : (Finsupp.single (1 : Fin 2) (1 : ℝ)) ≠ 0 := by simp
    have hpos := hpd.2 hv_ne
    simp [Finsupp.sum_single_index, kropinaPaperCoeffMatrix_apply, hW2, p₀] at hpos
  have hnot_mct :
      ∀ C : ℝ, ¬ IsMeanCurvatureTypeCoeffs C (fun _ _ q ↦ kropinaPaperCoeffMatrix q) := by
    intro C hC
    exact hnot_pd (hC.posDef 0 0 p₀)
  exact ⟨hW2, hξ₀_ne, hquad, hform, hnot_pd, hnot_mct⟩

/-- **Refutation of Section 4 Case 2.** As `W² = 1 + ‖p‖² → 3⁺`, the upper ellipticity ratio of
`kropinaPaperCoeffMatrix p` relative to `invGraphMetricForm p` diverges to `+∞`: for every `C : ℝ`
there exist `p, ξ ∈ ℝ²` with `3 < 1 + ‖p‖²` and `ξ ≠ 0` such that
`(1 + C) * invGraphMetricForm p ξ < ∑ i, ∑ j, kropinaPaperCoeffMatrix p i j * ξ i * ξ j`. -/
theorem refute_sec4_case2_unbounded_as_W2_to_3 :
    ∀ C : ℝ, ∃ (p ξ : EuclideanSpace ℝ (Fin 2)),
      3 < 1 + ‖p‖ ^ 2 ∧ ξ ≠ 0 ∧
      (1 + C) * invGraphMetricForm p ξ <
        ∑ i : Fin 2, ∑ j : Fin 2, kropinaPaperCoeffMatrix p i j * ξ i * ξ j := by
  intro C
  let δ : ℝ := 1 / (max C 0 + 1)
  have hden_pos : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
  have hδ_pos : 0 < δ := div_pos zero_lt_one hden_pos
  have h2δ_nonneg : 0 ≤ 2 + δ := by linarith
  have h3δ_pos : 0 < 3 + δ := by linarith
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (2 + δ), 0]
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hp_sq : ‖p‖ ^ 2 = 2 + δ := by
    rw [norm_sq_toLp_fin2, Real.sq_sqrt h2δ_nonneg]
    ring
  have hW2 : 1 + ‖p‖ ^ 2 = 3 + δ := by linarith
  have hW2_gt : 3 < 1 + ‖p‖ ^ 2 := by linarith
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [ξ] at h1
  have hform : invGraphMetricForm p ξ = 1 / (3 + δ) := by
    rw [invGraphMetricForm_apply, hW2, norm_sq_toLp_fin2, inner_toLp_fin2]
    have hmul : Real.sqrt (2 + δ) * 1 + 0 * 0 = Real.sqrt (2 + δ) := by ring
    rw [hmul, Real.sq_sqrt h2δ_nonneg]
    field_simp [h3δ_pos.ne']
    ring
  have hquad :
      (∑ i : Fin 2, ∑ j : Fin 2, kropinaPaperCoeffMatrix p i j * ξ i * ξ j) =
        (3 * δ + 12) / (δ * (3 + δ)) := by
    have h3δ_gt : 3 < 3 + δ := by linarith
    simp only [Fin.sum_univ_two, kropinaPaperCoeffMatrix_apply, hW2, h3δ_gt, ↓reduceIte]
    simp only [p, ξ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq,
      mul_zero, zero_mul, add_zero, mul_one]
    have hsq1 : Real.sqrt (2 + δ) * Real.sqrt (2 + δ) = 2 + δ :=
      Real.mul_self_sqrt h2δ_nonneg
    have hsq2 : Real.sqrt (3 + δ) * Real.sqrt (3 + δ) = 3 + δ :=
      Real.mul_self_sqrt h3δ_pos.le
    have hsqrt3_ne : Real.sqrt (3 + δ) ≠ 0 := (Real.sqrt_pos.mpr h3δ_pos).ne'
    have h2δ_ne : 2 + δ ≠ 0 := by linarith
    have h3δ_sub1 : 3 + δ - 1 = 2 + δ := by ring
    have h3δ_sub3 : 3 + δ - 3 = δ := by ring
    rw [h3δ_sub1, h3δ_sub3]
    have hterm1 :
        1 / Real.sqrt (3 + δ) * Real.sqrt (2 + δ) *
          (1 / Real.sqrt (3 + δ) * Real.sqrt (2 + δ)) = (2 + δ) / (3 + δ) := by
      calc 1 / Real.sqrt (3 + δ) * Real.sqrt (2 + δ) *
              (1 / Real.sqrt (3 + δ) * Real.sqrt (2 + δ))
          = (Real.sqrt (2 + δ) * Real.sqrt (2 + δ)) /
              (Real.sqrt (3 + δ) * Real.sqrt (3 + δ)) := by ring
        _ = (2 + δ) / (3 + δ) := by rw [hsq1, hsq2]
    rw [hterm1, hsq1]
    field_simp [hδ_pos.ne', h2δ_ne, h3δ_pos.ne']
    ring
  refine ⟨p, ξ, hW2_gt, hξ_ne, ?_⟩
  rw [hform, hquad]
  have hCδ : C * δ < 1 := by
    have hle : C ≤ max C 0 := le_max_left C 0
    have hlt : C < max C 0 + 1 := by linarith
    calc C * δ = C / (max C 0 + 1) := by dsimp only [δ]; ring
      _ < (max C 0 + 1) / (max C 0 + 1) := div_lt_div_of_pos_right hlt hden_pos
      _ = 1 := div_self hden_pos.ne'
  rw [show (1 + C) * (1 / (3 + δ)) = ((1 + C) * δ) / (δ * (3 + δ)) by
    field_simp [hδ_pos.ne', h3δ_pos.ne']]
  exact div_lt_div_of_pos_right (by linarith) (mul_pos hδ_pos h3δ_pos)

end PaperCoeffDisproofs

/-! ### 2. Clamped Mean-Curvature-Type Coefficients for `W² ≥ m > 3` -/

section ClampedMeanCurvatureType

/-- Clamped rank-one perturbation weight for the graphical Kropina minimal surface operator on
`W² = 1 + ‖p‖² ≥ m > 3`, truncated to `0` for `1 + ‖p‖² < m`. -/
noncomputable def kropinaClampedFactor (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if m ≤ 1 + ‖p‖ ^ 2 then
    2 * ((1 + ‖p‖ ^ 2) + 3) / (((1 + ‖p‖ ^ 2) - 1) * ((1 + ‖p‖ ^ 2) - 3))
  else 0

/-- Definitional formula for `kropinaClampedFactor`. -/
theorem kropinaClampedFactor_def (m : ℝ) :
    kropinaClampedFactor m = fun p ↦
      if m ≤ 1 + ‖p‖ ^ 2 then
        2 * ((1 + ‖p‖ ^ 2) + 3) / (((1 + ‖p‖ ^ 2) - 1) * ((1 + ‖p‖ ^ 2) - 3))
      else 0 := by rfl

/-- Pointwise evaluation of `kropinaClampedFactor`. -/
@[simp, grind =]
theorem kropinaClampedFactor_apply (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    kropinaClampedFactor m p =
      if m ≤ 1 + ‖p‖ ^ 2 then
        2 * ((1 + ‖p‖ ^ 2) + 3) / (((1 + ‖p‖ ^ 2) - 1) * ((1 + ‖p‖ ^ 2) - 3))
      else 0 := by rfl

/-- Normalized gradient direction `v(p) = (1 / √(1 + ‖p‖²)) • p` appearing in the rank-one
perturbation of `invGraphMetricMatrix p`. -/
noncomputable def kropinaClampedVec (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / Real.sqrt (1 + ‖p‖ ^ 2)) • p

/-- Definitional formula for `kropinaClampedVec`. -/
theorem kropinaClampedVec_def :
    kropinaClampedVec = fun p ↦ (1 / Real.sqrt (1 + ‖p‖ ^ 2)) • p := by rfl

/-- Pointwise evaluation of `kropinaClampedVec`. -/
@[simp, grind =]
theorem kropinaClampedVec_apply (p : EuclideanSpace ℝ (Fin 2)) :
    kropinaClampedVec p = (1 / Real.sqrt (1 + ‖p‖ ^ 2)) • p := by rfl

/-- Global clamped coefficient matrix
`invGraphMetricRankOnePerturb p (kropinaClampedFactor m p) (kropinaClampedVec p)` agreeing with
the Kropina minimal graph operator on `1 + ‖p‖² ≥ m > 3`. -/
noncomputable def kropinaClampedMatrix (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  invGraphMetricRankOnePerturb p (kropinaClampedFactor m p) (kropinaClampedVec p)

/-- Definitional formula for `kropinaClampedMatrix`. -/
theorem kropinaClampedMatrix_def (m : ℝ) :
    kropinaClampedMatrix m = fun p ↦
      invGraphMetricRankOnePerturb p (kropinaClampedFactor m p) (kropinaClampedVec p) := by rfl

/-- Entrywise evaluation of `kropinaClampedMatrix`. -/
@[simp, grind =]
theorem kropinaClampedMatrix_apply (m : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    kropinaClampedMatrix m p i j =
      (if i = j then (1 : ℝ) else 0) - p i * p j / (1 + ‖p‖ ^ 2) +
        (if m ≤ 1 + ‖p‖ ^ 2 then
          2 * ((1 + ‖p‖ ^ 2) + 3) / (((1 + ‖p‖ ^ 2) - 1) * ((1 + ‖p‖ ^ 2) - 3))
        else 0) *
          ((1 / Real.sqrt (1 + ‖p‖ ^ 2) * p i) * (1 / Real.sqrt (1 + ‖p‖ ^ 2) * p j)) := by
  change invGraphMetricRankOnePerturb p (kropinaClampedFactor m p) (kropinaClampedVec p) i j = _
  simp [invGraphMetricRankOnePerturb_apply, invGraphMetricMatrix_apply,
    kropinaClampedFactor_apply, kropinaClampedVec_apply]

private lemma norm_sq_add_inner_sq_kropinaClampedVec (p : EuclideanSpace ℝ (Fin 2)) :
    ‖kropinaClampedVec p‖ ^ 2 + ⟪p, kropinaClampedVec p⟫ ^ 2 = ‖p‖ ^ 2 := by
  have hW_pos : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hsqrt_sq : Real.sqrt (1 + ‖p‖ ^ 2) ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt hW_pos.le
  rw [kropinaClampedVec_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_self_eq_norm_sq, mul_pow, div_pow, one_pow, hsqrt_sq]
  field_simp [hW_pos.ne']

/-- For every `m > 3`, the clamped matrix family `kropinaClampedMatrix m` is globally of
`(2 + 12 / (m - 3))`-mean-curvature type on `ℝ²`. -/
theorem isMeanCurvatureTypeCoeffs_kropinaClampedMatrix {m : ℝ} (hm : 3 < m) :
    IsMeanCurvatureTypeCoeffs (2 + 12 / (m - 3)) (fun _ _ p ↦ kropinaClampedMatrix m p) := by
  have hfun : (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) ↦
      kropinaClampedMatrix m p) =
      fun _ _ p ↦ invGraphMetricRankOnePerturb p (kropinaClampedFactor m p)
        (kropinaClampedVec p) := by
    ext _ _ p i j
    rw [kropinaClampedMatrix_def]
  rw [hfun]
  have hm3 : 0 < m - 3 := by linarith
  refine isMeanCurvatureTypeCoeffs_invGraphMetricRankOnePerturb ?_ ?_
  · intro _ _ p
    rw [norm_sq_add_inner_sq_kropinaClampedVec, kropinaClampedFactor_apply]
    split_ifs with h
    · have hW1 : 0 < 1 + ‖p‖ ^ 2 - 1 := by linarith
      have hW3 : 0 < 1 + ‖p‖ ^ 2 - 3 := by linarith
      have hWnum : 0 < 1 + ‖p‖ ^ 2 + 3 := by linarith
      positivity
    · simp
  · intro _ _ p
    rw [norm_sq_add_inner_sq_kropinaClampedVec, kropinaClampedFactor_apply]
    split_ifs with h
    · have hW1_eq : 1 + ‖p‖ ^ 2 - 1 = ‖p‖ ^ 2 := by ring
      have hW1_pos : 0 < ‖p‖ ^ 2 := by linarith
      have hp_ne : ‖p‖ ≠ 0 := by
        intro h0
        rw [h0] at hW1_pos
        norm_num at hW1_pos
      have hW3_pos : 0 < 1 + ‖p‖ ^ 2 - 3 := by linarith
      have hsimpl :
          2 * (1 + ‖p‖ ^ 2 + 3) / ((1 + ‖p‖ ^ 2 - 1) * (1 + ‖p‖ ^ 2 - 3)) * ‖p‖ ^ 2 =
            2 + 12 / (1 + ‖p‖ ^ 2 - 3) := by
        rw [hW1_eq]
        field_simp [hp_ne, hW3_pos.ne']
        ring
      rw [hsimpl]
      have hdiv : 12 / (1 + ‖p‖ ^ 2 - 3) ≤ 12 / (m - 3) :=
        div_le_div_of_nonneg_left (by norm_num) hm3 (by linarith)
      linarith
    · rw [zero_mul]
      positivity

/-- Exact operator factorization on the steep region `W² = graphW2 f x ≥ m > 3`:
`kropinaGraphPDELHS f x = (W² - 1)(W² - 3) · meanCurvatureTypeOp (kropinaClampedMatrix m) f x`. -/
theorem kropinaGraphPDELHS_eq_mul_meanCurvatureTypeOp {m : ℝ} (hm : 3 < m)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hW2 : m ≤ graphW2 f x) :
    kropinaGraphPDELHS f x =
      (graphW2 f x - 1) * (graphW2 f x - 3) *
        meanCurvatureTypeOp (fun _ _ p ↦ kropinaClampedMatrix m p) f x := by
  have hW_eq : 1 + ‖∇ f x‖ ^ 2 = graphW2 f x :=
    (graphW2_eq_one_add_norm_sq_gradient f x).symm
  have hW_pos : 0 < graphW2 f x := graphW2_pos f x
  have hW1_ne : graphW2 f x - 1 ≠ 0 := by linarith
  have hW3_ne : graphW2 f x - 3 ≠ 0 := by linarith
  have hsqrt_sq : Real.sqrt (graphW2 f x) * Real.sqrt (graphW2 f x) = graphW2 f x :=
    Real.mul_self_sqrt hW_pos.le
  rw [kropinaGraphPDELHS_apply, meanCurvatureTypeOp_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [kropinaClampedMatrix_apply, scalarPartialDeriv2_apply, scalarPartialDeriv_eq_gradient,
    scalarPartialDeriv_eq_gradient]
  simp only [hW_eq, hW2, ↓reduceIte]
  have hprod :
      1 / Real.sqrt (graphW2 f x) * (∇ f x) ε * (1 / Real.sqrt (graphW2 f x) * (∇ f x) η) =
        (∇ f x) ε * (∇ f x) η / graphW2 f x := by
    calc 1 / Real.sqrt (graphW2 f x) * (∇ f x) ε *
            (1 / Real.sqrt (graphW2 f x) * (∇ f x) η)
        = (∇ f x) ε * (∇ f x) η / (Real.sqrt (graphW2 f x) * Real.sqrt (graphW2 f x)) := by ring
      _ = (∇ f x) ε * (∇ f x) η / graphW2 f x := by rw [hsqrt_sq]
  rw [hprod]
  field_simp [hW1_ne, hW3_ne, hW_pos.ne']

end ClampedMeanCurvatureType

/-! ### 3. Radial Graph Bridge and Proper-Domain Refutations of Literal Theorem 1.2 -/

section RadialGraphBridge

/-- Radially symmetric graph height function `radialGraphFun h x = h ‖x‖` on `ℝ²`. -/
noncomputable def radialGraphFun (h : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  h ‖x‖

/-- Definitional formula for `radialGraphFun`. -/
theorem radialGraphFun_def (h : ℝ → ℝ) :
    radialGraphFun h = fun x ↦ h ‖x‖ := by rfl

/-- Pointwise evaluation of `radialGraphFun`. -/
@[simp, grind =]
theorem radialGraphFun_apply (h : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialGraphFun h x = h ‖x‖ := by rfl

/-- Smoothness transfer for a radial graph `radialGraphFun h` away from the origin. -/
theorem contDiffAt_radialGraphFun {k : WithTop ℕ∞} {h : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hh : ContDiffAt ℝ k h ‖x‖) (hx : x ≠ 0) :
    ContDiffAt ℝ k (radialGraphFun h) x := by
  rw [radialGraphFun_def]
  exact hh.comp x (contDiffAt_id.norm ℝ hx)

private lemma hasFDerivAt_euclideanNorm {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinner_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) =
      fun y ↦ Real.sqrt ⟪y, y⟫ := by
    ext y
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪y, y⟫)
      (2 • innerSL ℝ x) x := by
    have h := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    refine h.congr_fderiv ?_
    ext v
    simp [real_inner_comm, two_mul]
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt ⟪x, x⟫)) ⟪x, x⟫ :=
    Real.hasDerivAt_sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)
  rw [hinner_eq]
  refine (hsqrt.comp_hasFDerivAt (f := fun y ↦ ⟪y, y⟫) x hsq).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x), innerSL_apply_apply]
  field_simp [hnorm_pos.ne']
  ring

private lemma hasFDerivAt_radialGraphFun {h : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hh : DifferentiableAt ℝ h ‖x‖) (hx : x ≠ 0) :
    HasFDerivAt (radialGraphFun h) ((deriv h ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
  rw [radialGraphFun_def]
  refine (hh.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_euclideanNorm hx)).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- The gradient of `radialGraphFun h` at `x ≠ 0` is `(h'(‖x‖) / ‖x‖) • x`. -/
theorem gradient_radialGraphFun {h : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hh : DifferentiableAt ℝ h ‖x‖) (hx : x ≠ 0) :
    ∇ (radialGraphFun h) x = (deriv h ‖x‖ / ‖x‖) • x := by
  have hhg : HasGradientAt (radialGraphFun h) ((deriv h ‖x‖ / ‖x‖) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hasFDerivAt_radialGraphFun hh hx).congr_fderiv ?_
    ext v
    simp
  exact hhg.gradient

/-- The squared gradient norm of `radialGraphFun h` at `x ≠ 0` equals `h'(‖x‖)²`. -/
theorem norm_sq_gradient_radialGraphFun {h : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hh : DifferentiableAt ℝ h ‖x‖) (hx : x ≠ 0) :
    ‖∇ (radialGraphFun h) x‖ ^ 2 = deriv h ‖x‖ ^ 2 := by
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [gradient_radialGraphFun hh hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  field_simp [hnorm_ne]

/-- Second coordinate partial derivatives of a `C²` radial graph `radialGraphFun h` at `x ≠ 0`. -/
theorem scalarPartialDeriv2_radialGraphFun {h : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hh : ContDiffAt ℝ 2 h ‖x‖) (hx : x ≠ 0) (ε η : Fin 2) :
    scalarPartialDeriv2 (radialGraphFun h) x ε η =
      (deriv (deriv h) ‖x‖ - deriv h ‖x‖ / ‖x‖) * (x ε * x η / ‖x‖ ^ 2) +
        (deriv h ‖x‖ / ‖x‖) * (if ε = η then (1 : ℝ) else 0) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_ne : ‖x‖ ≠ 0 := hnorm_pos.ne'
  obtain ⟨u, hu_nhds, hcu⟩ := hh.contDiffOn (m := 2) le_rfl (by simp)
  have hu_int : ‖x‖ ∈ interior u := mem_interior_iff_mem_nhds.mpr hu_nhds
  have hcu_int : ContDiffOn ℝ 2 h (interior u) := hcu.mono interior_subset
  have hderiv_cd : ContDiffOn ℝ 1 (deriv h) (interior u) :=
    hcu_int.deriv_of_isOpen isOpen_interior (m := 1) (by norm_cast)
  have hh_diff_on : ∀ r ∈ interior u, DifferentiableAt ℝ h r := fun r hr ↦
    (hcu_int.differentiableOn (by norm_num)).differentiableAt (isOpen_interior.mem_nhds hr)
  have hderiv_diff : DifferentiableAt ℝ (deriv h) ‖x‖ :=
    (hderiv_cd.differentiableOn one_ne_zero).differentiableAt (isOpen_interior.mem_nhds hu_int)
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) ⁻¹' interior u ∩ {(0 : EuclideanSpace ℝ (Fin 2))}ᶜ
  have hV_open : IsOpen V :=
    (isOpen_interior.preimage continuous_norm).inter isOpen_compl_singleton
  have hxV : x ∈ V := ⟨hu_int, hx⟩
  have hev : fderiv ℝ (radialGraphFun h) =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (deriv h ‖y‖ / ‖y‖) • innerSL ℝ y := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV_open.mem_nhds hxV, fun y hy ↦ ?_⟩
    exact (hasFDerivAt_radialGraphFun (hh_diff_on ‖y‖ hy.1) hy.2).fderiv
  have hq_deriv : HasDerivAt (fun r : ℝ ↦ deriv h r / r)
      ((deriv (deriv h) ‖x‖ * ‖x‖ - deriv h ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hderiv_diff.hasDerivAt.div (hasDerivAt_id ‖x‖) hnorm_ne
  have hcoeff_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ deriv h ‖y‖ / ‖y‖)
      (((deriv (deriv h) ‖x‖ - deriv h ‖x‖ / ‖x‖) / ‖x‖ ^ 2) • innerSL ℝ x) x := by
    refine (hq_deriv.comp_hasFDerivAt x (hasFDerivAt_euclideanNorm hx)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    field_simp [hnorm_ne]
  let I : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := innerSL ℝ
  have hI : ∀ u v : EuclideanSpace ℝ (Fin 2), I u v = ⟪u, v⟫ := fun u v ↦
    innerSL_apply_apply (𝕜 := ℝ) u v
  have hprod : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (deriv h ‖y‖ / ‖y‖) • I y)
      ((deriv h ‖x‖ / ‖x‖) • I +
        (((deriv (deriv h) ‖x‖ - deriv h ‖x‖ / ‖x‖) / ‖x‖ ^ 2) • innerSL ℝ x).smulRight (I x))
      x :=
    hcoeff_fd.smul I.hasFDerivAt
  rw [scalarPartialDeriv2_apply, hev.fderiv_eq, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hI,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply,
    star_trivial]
  by_cases hεη : ε = η
  · subst hεη
    simp only [↓reduceIte, EuclideanSpace.single, PiLp.single_apply]
    ring
  · simp only [hεη, Ne.symm hεη, ↓reduceIte, EuclideanSpace.single, PiLp.single_apply, mul_zero,
      add_zero]
    ring

/-- Exact evaluation of `kropinaGraphPDELHS` on a `C²` radial graph `radialGraphFun h` at `x ≠ 0`:
it factors into the radial Kropina minimal graph ODE. -/
theorem kropinaGraphPDELHS_radialGraphFun {h : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hh : ContDiffAt ℝ 2 h ‖x‖) (hx : x ≠ 0) :
    kropinaGraphPDELHS (radialGraphFun h) x =
      (deriv h ‖x‖ ^ 2 / (‖x‖ * (1 + deriv h ‖x‖ ^ 2))) *
        (3 * ‖x‖ * (deriv h ‖x‖ ^ 2 + 2) * deriv (deriv h) ‖x‖ +
          (deriv h ‖x‖ ^ 2 - 2) * (deriv h ‖x‖ ^ 2 + 1) * deriv h ‖x‖) := by
  have hh_diff : DifferentiableAt ℝ h ‖x‖ := hh.differentiableAt (by simp)
  have hnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hW_eq : graphW2 (radialGraphFun h) x = 1 + deriv h ‖x‖ ^ 2 := by
    rw [graphW2_eq_one_add_norm_sq_gradient, norm_sq_gradient_radialGraphFun hh_diff hx]
  have hW_ne : 1 + deriv h ‖x‖ ^ 2 ≠ 0 := by positivity
  have hpd1 : ∀ ε : Fin 2, scalarPartialDeriv (radialGraphFun h) x ε = deriv h ‖x‖ * x ε / ‖x‖ := by
    intro ε
    rw [scalarPartialDeriv_eq_gradient, gradient_radialGraphFun hh_diff hx, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hnorm_sq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hx1_sq : x 1 ^ 2 = ‖x‖ ^ 2 - x 0 ^ 2 := by linarith
  have hx1_4 : x 1 ^ 4 = (‖x‖ ^ 2 - x 0 ^ 2) ^ 2 := by
    rw [show x 1 ^ 4 = (x 1 ^ 2) ^ 2 by ring, hx1_sq]
  rw [kropinaGraphPDELHS_apply, hW_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, hpd1,
    scalarPartialDeriv2_radialGraphFun hh hx]
  field_simp [hnorm_ne, hW_ne]
  ring_nf
  rw [hx1_4, hx1_sq]
  ring

/-- **Refutation 1 of Literal Theorem 1.2 (Cone Counterexample on an Open Ball).**
For every `b > 0`, there exist a nonempty connected convex open ball `U ⊂ ℝ² \ {0}` and a `C^∞`
cone graph `f(x) = √2 · ‖x‖` satisfying `‖∇ f x‖² = 2 ≥ 2` and Shen minimality in
`minkowskiKropina3 b` at every `x ∈ U`, yet `f` is not affine on `U`. -/
theorem refute_theorem_1_2_cone_counterexample {b : ℝ} (hb : 0 < b) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen U ∧ IsConnected U ∧ Convex ℝ U ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ x ∈ U, 2 ≤ ‖∇ f x‖ ^ 2) ∧
      (∀ x ∈ U, IsShenMinimalImmersionAt (minkowskiKropina3 b) (graphImmersion f) x) ∧
      ¬ IsAffineGraphFunOn U f := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x₀ (1 / 2)
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_toLp_fin2]
      norm_num
    nlinarith [norm_nonneg x₀]
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_conv : Convex ℝ U := convex_ball x₀ (1 / 2)
  have hx₀_mem : x₀ ∈ U := Metric.mem_ball_self (by norm_num)
  have hU_conn : IsConnected U := ⟨⟨x₀, hx₀_mem⟩, hU_conv.isPreconnected⟩
  have hx_ne : ∀ x ∈ U, x ≠ 0 := by
    intro x hx h0
    rw [Metric.mem_ball, dist_eq_norm, h0, zero_sub, norm_neg, hx₀_norm] at hx
    norm_num at hx
  refine ⟨U, coneGraphFun (Real.sqrt 2), hU_open, hU_conn, hU_conv,
    (contDiffOn_coneGraphFun (Real.sqrt 2)).mono (fun x hx ↦ hx_ne x hx), ?_, ?_, ?_⟩
  · intro x hx
    rw [norm_sq_gradient_coneGraphFun (Real.sqrt 2) (hx_ne x hx), Real.sq_sqrt (by norm_num)]
  · intro x hx
    exact isShenMinimalImmersionAt_coneGraphFun_sqrtTwo hb.ne' (hx_ne x hx)
  · intro haff
    obtain ⟨a, c, hac⟩ := isAffineGraphFunOn_iff.mp haff
    have heq : coneGraphFun (Real.sqrt 2) =ᶠ[𝓝 x₀] fun y ↦ a + ⟪c, y⟫ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hx₀_mem, hac⟩
    have hfd2 : fderiv ℝ (fderiv ℝ (coneGraphFun (Real.sqrt 2))) x₀ = 0 := by
      rw [heq.fderiv.fderiv_eq]
      have hlin : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ a + ⟪c, y⟫) =
          fun _ ↦ innerSL ℝ c := by
        ext y v
        have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a + ⟪c, z⟫)
            (0 + innerSL ℝ c) y :=
          (hasFDerivAt_const a y).fun_add (innerSL ℝ c).hasFDerivAt
        rw [zero_add] at h1
        rw [h1.fderiv]
      rw [hlin, fderiv_const_apply]
    have hpd2_zero : scalarPartialDeriv2 (coneGraphFun (Real.sqrt 2)) x₀ 1 1 = 0 := by
      simp [scalarPartialDeriv2_apply, hfd2]
    have hcone_eq : coneGraphFun (Real.sqrt 2) = radialGraphFun (fun r : ℝ ↦ Real.sqrt 2 * r) := by
      ext y
      rw [coneGraphFun_apply, radialGraphFun_apply]
    have hh_cd2 : ContDiffAt ℝ 2 (fun r : ℝ ↦ Real.sqrt 2 * r) ‖x₀‖ :=
      contDiffAt_const.mul contDiffAt_id
    have hderiv1 : deriv (fun r : ℝ ↦ Real.sqrt 2 * r) 1 = Real.sqrt 2 := by
      simp
    have hpd2_val : scalarPartialDeriv2 (coneGraphFun (Real.sqrt 2)) x₀ 1 1 = Real.sqrt 2 := by
      rw [hcone_eq, scalarPartialDeriv2_radialGraphFun hh_cd2 (hx_ne x₀ hx₀_mem) 1 1, hx₀_norm,
        hderiv1]
      have hx01 : x₀ 1 = 0 := rfl
      rw [hx01]
      simp
    rw [hpd2_val] at hpd2_zero
    exact (Real.sqrt_pos.mpr (by norm_num)).ne' hpd2_zero

/-- **Refutation 2 of Literal Theorem 1.2 (Strictly Steep Non-Conical Radial Counterexample
on an Open Ball).** For every `b > 0`, there exist a nonempty connected convex open ball
`U ⊂ ℝ² \ {0}` and a `C^∞` radial function `f : ℝ² → ℝ` satisfying the strict gradient lower bound
`3 < ‖∇ f x‖²` (hence `4 < W²`) and Shen minimality in `minkowskiKropina3 b` at every `x ∈ U`, yet
`f` is not affine on `U`. -/
theorem refute_theorem_1_2_strictly_steep_radial_counterexample {b : ℝ} (hb : 0 < b) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen U ∧ IsConnected U ∧ Convex ℝ U ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ x ∈ U, 3 < ‖∇ f x‖ ^ 2) ∧
      (∀ x ∈ U, IsShenMinimalImmersionAt (minkowskiKropina3 b) (graphImmersion f) x) ∧
      ¬ IsAffineGraphFunOn U f := by
  obtain ⟨r₁, r₂, h, hr₁_pos, hr₁_lt_r₂, hh_cd, hh_prop⟩ := exists_radial_minimal_graph_profile
  let r₀ : ℝ := (r₁ + r₂) / 2
  let ρ : ℝ := (r₂ - r₁) / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hr₀_mem : r₀ ∈ Set.Ioo r₁ r₂ := by dsimp only [r₀]; exact ⟨by linarith, by linarith⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r₀, 0]
  have hx₀_norm : ‖x₀‖ = r₀ := by
    have hsq : ‖x₀‖ ^ 2 = r₀ ^ 2 := by
      rw [norm_sq_toLp_fin2]
      ring
    nlinarith [norm_nonneg x₀]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball x₀ ρ
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := radialGraphFun h
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_conv : Convex ℝ U := convex_ball x₀ ρ
  have hx₀_mem : x₀ ∈ U := Metric.mem_ball_self hρ_pos
  have hU_conn : IsConnected U := ⟨⟨x₀, hx₀_mem⟩, hU_conv.isPreconnected⟩
  have hnorm_mem : ∀ x ∈ U, ‖x‖ ∈ Set.Ioo r₁ r₂ := by
    intro x hx
    have hdist : ‖x - x₀‖ < ρ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hx
    have habs : |‖x‖ - r₀| < ρ := by
      calc |‖x‖ - r₀| = |‖x‖ - ‖x₀‖| := by rw [hx₀_norm]
        _ ≤ ‖x - x₀‖ := abs_norm_sub_norm_le x x₀
        _ < ρ := hdist
    rw [abs_lt] at habs
    exact ⟨by dsimp only [r₀, ρ] at habs; linarith, by dsimp only [r₀, ρ] at habs; linarith⟩
  have hx_ne : ∀ x ∈ U, x ≠ 0 := by
    intro x hx h0
    have hmem := hnorm_mem x hx
    rw [h0, norm_zero] at hmem
    linarith [hmem.1]
  have hf_cd_at : ∀ x ∈ U, ContDiffAt ℝ ∞ f x := by
    intro x hx
    exact contDiffAt_radialGraphFun (hh_cd.contDiffAt (isOpen_Ioo.mem_nhds (hnorm_mem x hx)))
      (hx_ne x hx)
  refine ⟨U, f, hU_open, hU_conn, hU_conv, fun x hx ↦ (hf_cd_at x hx).contDiffWithinAt,
    ?_, ?_, ?_⟩
  · intro x hx
    have hh_diff : DifferentiableAt ℝ h ‖x‖ :=
      (hh_cd.contDiffAt (isOpen_Ioo.mem_nhds (hnorm_mem x hx))).differentiableAt (by simp)
    rw [norm_sq_gradient_radialGraphFun hh_diff (hx_ne x hx)]
    exact (hh_prop ‖x‖ (hnorm_mem x hx)).2.1
  · intro x hx
    have hh_cd2 : ContDiffAt ℝ 2 h ‖x‖ :=
      (hh_cd.contDiffAt (isOpen_Ioo.mem_nhds (hnorm_mem x hx))).of_le (by simp)
    have hh_diff : DifferentiableAt ℝ h ‖x‖ := hh_cd2.differentiableAt (by simp)
    have hf_cd2 : ContDiffAt ℝ 2 f x := (hf_cd_at x hx).of_le (by simp)
    have hgrad_ne : ∇ f x ≠ 0 := by
      intro h0
      have hgt : 3 < ‖∇ f x‖ ^ 2 := by
        rw [norm_sq_gradient_radialGraphFun hh_diff (hx_ne x hx)]
        exact (hh_prop ‖x‖ (hnorm_mem x hx)).2.1
      rw [h0, norm_zero, zero_pow two_ne_zero] at hgt
      linarith
    rw [proposition_4_1_graph_minimal_iff hb.ne' hf_cd2 hgrad_ne,
      kropinaGraphPDELHS_radialGraphFun hh_cd2 (hx_ne x hx),
      (hh_prop ‖x‖ (hnorm_mem x hx)).2.2.2, mul_zero]
  · intro haff
    obtain ⟨a, c, hac⟩ := isAffineGraphFunOn_iff.mp haff
    have heq : f =ᶠ[𝓝 x₀] fun y ↦ a + ⟪c, y⟫ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hx₀_mem, hac⟩
    have hfd2 : fderiv ℝ (fderiv ℝ f) x₀ = 0 := by
      rw [heq.fderiv.fderiv_eq]
      have hlin : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ a + ⟪c, y⟫) =
          fun _ ↦ innerSL ℝ c := by
        ext y v
        have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a + ⟪c, z⟫)
            (0 + innerSL ℝ c) y :=
          (hasFDerivAt_const a y).fun_add (innerSL ℝ c).hasFDerivAt
        rw [zero_add] at h1
        rw [h1.fderiv]
      rw [hlin, fderiv_const_apply]
    have hpd2_zero : scalarPartialDeriv2 f x₀ 0 0 = 0 := by
      simp [scalarPartialDeriv2_apply, hfd2]
    have hh_cd2 : ContDiffAt ℝ 2 h ‖x₀‖ :=
      (hh_cd.contDiffAt (isOpen_Ioo.mem_nhds (hnorm_mem x₀ hx₀_mem))).of_le (by simp)
    have hpd2_val : scalarPartialDeriv2 f x₀ 0 0 = deriv (deriv h) r₀ := by
      rw [scalarPartialDeriv2_radialGraphFun hh_cd2 (hx_ne x₀ hx₀_mem) 0 0, hx₀_norm]
      have hx00 : x₀ 0 = r₀ := rfl
      rw [hx00]
      simp only [↓reduceIte]
      field_simp [hr₀_pos.ne']
      ring
    rw [hpd2_val] at hpd2_zero
    exact (hh_prop r₀ hr₀_mem).2.2.1 hpd2_zero

end RadialGraphBridge

/-! ### 4. Sharp Repaired Entire Bernstein Theorems on `ℝ²` and Non-Vacuity -/

section RepairedBernstein

/-- **Sharp Repaired Theorem 1.2 (Entire Strict Gradient Bound).** Every global `C²` Shen-minimal
graph `f : ℝ² → ℝ` in `minkowskiKropina3 b` (`b ≠ 0`) with a uniform strict gradient lower bound
`‖∇ f x‖² ≥ m > 2` (equivalently `W² ≥ m + 1 > 3`) is affine. -/
theorem repaired_theorem_1_2_entire_strict_grad_bound {b m : ℝ} (hb : b ≠ 0) (hm : 2 < m)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 2 f)
    (hgrad : ∀ x, m ≤ ‖∇ f x‖ ^ 2)
    (hmin : ∀ x, IsShenMinimalImmersionAt (minkowskiKropina3 b) (graphImmersion f) x) :
    IsAffineGraphFun f := by
  have hm1 : 3 < m + 1 := by linarith
  have hcoeffs := isMeanCurvatureTypeCoeffs_kropinaClampedMatrix hm1
  have hpde : SatisfiesMeanCurvatureTypePDE (fun _ _ p ↦ kropinaClampedMatrix (m + 1) p) f := by
    rw [satisfiesMeanCurvatureTypePDE_iff]
    refine ⟨hf, fun x ↦ ?_⟩
    have hgx : m ≤ ‖∇ f x‖ ^ 2 := hgrad x
    have hgrad_ne : ∇ f x ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hgx
      linarith
    have hW2 : m + 1 ≤ graphW2 f x := by
      rw [graphW2_eq_one_add_norm_sq_gradient]
      linarith
    have hlhs : kropinaGraphPDELHS f x = 0 :=
      (proposition_4_1_graph_minimal_iff hb hf.contDiffAt hgrad_ne).mp (hmin x)
    rw [kropinaGraphPDELHS_eq_mul_meanCurvatureTypeOp hm1 hW2] at hlhs
    have hfac_ne : (graphW2 f x - 1) * (graphW2 f x - 3) ≠ 0 :=
      mul_ne_zero (by linarith) (by linarith)
    exact (mul_eq_zero.mp hlhs).resolve_left hfac_ne
  exact simon_meanCurvatureType_bernstein hcoeffs hpde

/-- **Sharp Repaired Theorem 1.2 (Entire Boundary Case `‖∇ f x‖² = 2`).** Every global `C²`
function `f : ℝ² → ℝ` satisfying `‖∇ f x‖² = 2` everywhere is affine. -/
theorem repaired_theorem_1_2_entire_boundary_grad_sq_eq_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hgrad : ∀ x, ‖∇ f x‖ ^ 2 = 2) :
    IsAffineGraphFun f :=
  remark_4_1_entire_eikonal_isAffine hf hgrad

/-- **Standing-Hypothesis Non-Vacuity.** The hypotheses of
`repaired_theorem_1_2_entire_strict_grad_bound` are jointly inhabited by a genuine steep affine
graph in `minkowskiKropina3 1`. -/
theorem theorem_1_2_standing_hypotheses_nonvacuous :
    ∃ (b m : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < b ∧ 2 < m ∧ ContDiff ℝ ∞ f ∧ (∀ x, m ≤ ‖∇ f x‖ ^ 2) ∧
      (∀ x, IsShenMinimalImmersionAt (minkowskiKropina3 b) (graphImmersion f) x) ∧
      IsAffineGraphFun f := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 0 + ⟪c, x⟫
  have hc_ne : c ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num [c] at h1
  have haff : IsAffineGraphFun f := isAffineGraphFun_add_inner 0 c
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin 2), ∇ f x = c := by
    intro x
    have hfd : HasFDerivAt f (innerSL ℝ c) x := by
      simpa [f] using (hasFDerivAt_const (0 : ℝ) x).fun_add (innerSL ℝ c).hasFDerivAt
    have hhg : HasGradientAt f c x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hfd
    exact hhg.gradient
  refine ⟨1, 3, f, zero_lt_one, by norm_num, haff.contDiff (k := ∞), ?_, ?_, haff⟩
  · intro x
    rw [hgrad_eq x, norm_sq_toLp_fin2]
    norm_num
  · intro x
    exact isShenMinimalImmersionAt_graphImmersion_of_affine one_ne_zero 0 hc_ne x

end RepairedBernstein

end Papers.arxiv_2102_05834
