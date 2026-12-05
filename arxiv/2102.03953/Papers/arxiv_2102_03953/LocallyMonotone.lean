module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryaman Gupta, Simon Rubinstein-Salzedo,
   "Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$", arXiv:2102.03953,
   https://arxiv.org/abs/2102.03953. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2102_03953.Basic
public import TauCeti.Topology.JordanCurve.Interval

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Strong Local Monotonicity, $C^1$ Regularity, and Concrete Jordan Curves

Section 5 (``) strong local monotonicity prerequisites for Aryaman Gupta and Simon
Rubinstein-Salzedo, *Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$*
(`arXiv:2102.03953v1`, `CC0 1.0`).

## Main declarations

* `Papers.arxiv_2102_03953.axisProj`, `Papers.arxiv_2102_03953.IsMonotoneOrAntitoneOn`,
  `Papers.arxiv_2102_03953.IsStronglyLocallyMonotoneAt`,
  `Papers.arxiv_2102_03953.IsStronglyLocallyMonotoneCurveAt`,
  `Papers.arxiv_2102_03953.isStronglyLocallyMonotoneAt_of_contDiffAt`,
  `Papers.arxiv_2102_03953.isStronglyLocallyMonotoneCurveAt_of_contDiffAt`.
* `Papers.arxiv_2102_03953.unitCircleParam`,
  `Papers.arxiv_2102_03953.isStronglyLocallyMonotoneAt_unitCircleParam`,
  `Papers.arxiv_2102_03953.twistedCircle3D`,
  `Papers.arxiv_2102_03953.affineSpan_range_twistedCircle3D`,
  `Papers.arxiv_2102_03953.isStronglyLocallyMonotoneAt_twistedCircle3D`,
  `Papers.arxiv_2102_03953.isStronglyLocallyMonotoneCurveAt_twistedCircle3D`.

## Source correspondence & errata

* Section 5, Definition 5.1 (`main.tex` lines 407–411): `axisProj`, `IsMonotoneOrAntitoneOn`,
  `IsStronglyLocallyMonotoneAt`, `IsStronglyLocallyMonotoneCurveAt`.
* Definition 5.1 in `arXiv:2102.03953v1` literally normalizes $\overrightarrow{o\gamma(t)}$ rather
  than $\overrightarrow{op}$; this module uses the fixed-axis projection `axisProj` (see
  `Papers.arxiv_2102_03953.Errata` for counterexamples to the literal formula).
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2102_03953

/-! ### Repaired strong local monotonicity and $C^1$ regularity -/

section StronglyLocallyMonotone

/-- Orthogonal scalar projection of `x - o` onto the unit direction of `p - o`. -/
noncomputable def axisProj {n : ℕ} (o p x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x - o, (‖p - o‖⁻¹) • (p - o)⟫_ℝ

/-- Definitional unfolding of `axisProj`. -/
theorem axisProj_def {n : ℕ} (o p x : EuclideanSpace ℝ (Fin n)) :
    axisProj o p x = ⟪x - o, (‖p - o‖⁻¹) • (p - o)⟫_ℝ := by rfl

@[simp, grind =]
theorem axisProj_self_right {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) :
    axisProj o p o = 0 := by simp [axisProj]

@[simp, grind =]
theorem axisProj_self {n : ℕ} (o p : EuclideanSpace ℝ (Fin n)) :
    axisProj o p p = ‖p - o‖ := by
  rw [axisProj, inner_smul_right, real_inner_self_eq_norm_sq]
  rcases eq_or_ne ‖p - o‖ 0 with h | h
  · simp [h]
  · field_simp [h]

theorem axisProj_sub {n : ℕ} (o p x y : EuclideanSpace ℝ (Fin n)) :
    axisProj o p y - axisProj o p x = ⟪y - x, (‖p - o‖⁻¹) • (p - o)⟫_ℝ := by
  simp only [axisProj, ← inner_sub_left]; congr 1; abel

/-- A real function is monotone (nondecreasing or nonincreasing) on a set `s`. -/
def IsMonotoneOrAntitoneOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  MonotoneOn f s ∨ AntitoneOn f s

/-- Definitional unfolding of `IsMonotoneOrAntitoneOn`. -/
theorem isMonotoneOrAntitoneOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    IsMonotoneOrAntitoneOn f s = (MonotoneOn f s ∨ AntitoneOn f s) := by rfl

@[simp, grind =]
theorem isMonotoneOrAntitoneOn_iff (f : ℝ → ℝ) (s : Set ℝ) :
    IsMonotoneOrAntitoneOn f s ↔ MonotoneOn f s ∨ AntitoneOn f s := by rfl

/-- Repaired strong local monotonicity of a parametrization `γ` at `γ 0`: there exists
`ε ∈ (0, 1 / 2)` such that for every `p ∈ (cyclicArc γ '' (-ε, ε)) \ {γ 0}`,
`u ↦ axisProj (γ 0) p (cyclicArc γ u)` is monotone (nondecreasing or nonincreasing) on `(-ε, ε)`. -/
def IsStronglyLocallyMonotoneAt {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
    ∀ p ∈ (cyclicArc γ '' Set.Ioo (-ε) ε) \ {γ 0},
      IsMonotoneOrAntitoneOn (fun u ↦ axisProj (γ 0) p (cyclicArc γ u)) (Set.Ioo (-ε) ε)

/-- Definitional unfolding of `IsStronglyLocallyMonotoneAt`. -/
theorem isStronglyLocallyMonotoneAt_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsStronglyLocallyMonotoneAt γ =
      (∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ p ∈ (cyclicArc γ '' Set.Ioo (-ε) ε) \ {γ 0},
        IsMonotoneOrAntitoneOn (fun u ↦ axisProj (γ 0) p (cyclicArc γ u)) (Set.Ioo (-ε) ε)) := by
  rfl

@[simp, grind =]
theorem isStronglyLocallyMonotoneAt_iff {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsStronglyLocallyMonotoneAt γ ↔
      ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ p ∈ (cyclicArc γ '' Set.Ioo (-ε) ε) \ {γ 0},
        IsMonotoneOrAntitoneOn (fun u ↦ axisProj (γ 0) p (cyclicArc γ u)) (Set.Ioo (-ε) ε) := by
  rfl

/-- Set-level strong local monotonicity of a Jordan curve `J` at a basepoint `o`: `J` admits a
simple closed parametrization `γ` on `[0, 1]` with `γ 0 = o` satisfying
`IsStronglyLocallyMonotoneAt`. -/
def IsStronglyLocallyMonotoneCurveAt {n : ℕ} (J : Set (EuclideanSpace ℝ (Fin n)))
    (o : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
    ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
      γ '' Set.Icc 0 1 = J ∧ γ 0 = o ∧ IsStronglyLocallyMonotoneAt γ

/-- Definitional unfolding of `IsStronglyLocallyMonotoneCurveAt`. -/
theorem isStronglyLocallyMonotoneCurveAt_def {n : ℕ} (J : Set (EuclideanSpace ℝ (Fin n)))
    (o : EuclideanSpace ℝ (Fin n)) :
    IsStronglyLocallyMonotoneCurveAt J o =
      (∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
          γ '' Set.Icc 0 1 = J ∧ γ 0 = o ∧ IsStronglyLocallyMonotoneAt γ) := by
  rfl

@[simp, grind =]
theorem isStronglyLocallyMonotoneCurveAt_iff {n : ℕ} (J : Set (EuclideanSpace ℝ (Fin n)))
    (o : EuclideanSpace ℝ (Fin n)) :
    IsStronglyLocallyMonotoneCurveAt J o ↔
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧ Set.InjOn γ (Set.Ico 0 1) ∧
          γ '' Set.Icc 0 1 = J ∧ γ 0 = o ∧ IsStronglyLocallyMonotoneAt γ := by
  rfl

/-- Any curve satisfying `IsStronglyLocallyMonotoneCurveAt` at `o` is a Jordan curve in the sense
of `TauCeti.IsJordanCurve`. -/
theorem IsStronglyLocallyMonotoneCurveAt.isJordanCurve {n : ℕ}
    {J : Set (EuclideanSpace ℝ (Fin n))} {o : EuclideanSpace ℝ (Fin n)}
    (h : IsStronglyLocallyMonotoneCurveAt J o) : TauCeti.IsJordanCurve J := by
  rcases h with ⟨γ, hcont, hclosed, hinj, rfl, -, -⟩
  exact TauCeti.isJordanCurve_image_Icc zero_lt_one hcont hclosed hinj

/-- Any basepoint at which `J` is strongly locally monotone belongs to `J`. -/
theorem IsStronglyLocallyMonotoneCurveAt.mem {n : ℕ}
    {J : Set (EuclideanSpace ℝ (Fin n))} {o : EuclideanSpace ℝ (Fin n)}
    (h : IsStronglyLocallyMonotoneCurveAt J o) : o ∈ J := by
  rcases h with ⟨γ, -, -, -, hrange, h0, -⟩
  rw [← hrange, ← h0]
  exact Set.mem_image_of_mem γ (Set.left_mem_Icc.mpr zero_le_one)

private lemma inner_nonneg_of_mvi_approx {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {v w : EuclideanSpace ℝ (Fin n)} {u₁ u₂ : ℝ} (hvpos : 0 < ‖v‖)
    (hw_err : ‖w - v‖ ≤ ‖v‖ / 4) (hu₁₂ : u₁ ≤ u₂)
    (hm12 : ‖(f u₂ - f u₁) - (u₂ - u₁) • v‖ ≤ (‖v‖ / 4) * (u₂ - u₁)) :
    0 ≤ ⟪f u₂ - f u₁, w⟫_ℝ := by
  have hvw_norm : ‖w‖ ≤ (5 / 4 : ℝ) * ‖v‖ := by
    have h := norm_add_le v (w - v); rw [add_sub_cancel] at h; linarith
  have hin_vw : (3 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, w⟫_ℝ := by
    have hbd : -⟪v, w - v⟫_ℝ ≤ ‖v‖ * (‖v‖ / 4) :=
      (neg_le_abs _).trans
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw_err hvpos.le))
    have hid : ⟪v, w⟫_ℝ = ‖v‖ ^ 2 + ⟪v, w - v⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, add_sub_cancel]
    linarith
  have herr_in : -⟪(f u₂ - f u₁) - (u₂ - u₁) • v, w⟫_ℝ ≤
      (5 / 16 : ℝ) * ‖v‖ ^ 2 * (u₂ - u₁) := by
    calc -⟪(f u₂ - f u₁) - (u₂ - u₁) • v, w⟫_ℝ
        ≤ ‖(f u₂ - f u₁) - (u₂ - u₁) • v‖ * ‖w‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ((‖v‖ / 4) * (u₂ - u₁)) * ((5 / 4 : ℝ) * ‖v‖) :=
          mul_le_mul hm12 hvw_norm (norm_nonneg _) (by positivity)
      _ = (5 / 16 : ℝ) * ‖v‖ ^ 2 * (u₂ - u₁) := by ring
  have hmain := mul_le_mul_of_nonneg_left hin_vw (sub_nonneg.mpr hu₁₂)
  rw [show f u₂ - f u₁ = (u₂ - u₁) • v + ((f u₂ - f u₁) - (u₂ - u₁) • v) by abel,
    inner_add_left, real_inner_smul_left]
  have h1 : (7 / 16 : ℝ) * ‖v‖ ^ 2 * (u₂ - u₁) ≤
      (u₂ - u₁) * ⟪v, w⟫_ℝ + ⟪f u₂ - f u₁ - (u₂ - u₁) • v, w⟫_ℝ := by linarith
  exact (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)) (sub_nonneg.mpr hu₁₂)).trans h1

/-- Every $C^1$-regular point of `cyclicArc γ` with nonvanishing derivative satisfies strong local
monotonicity at `γ 0`. -/
theorem isStronglyLocallyMonotoneAt_of_contDiffAt {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hc1 : ContDiffAt ℝ 1 (cyclicArc γ) 0)
    (hderiv : deriv (cyclicArc γ) 0 ≠ 0) :
    IsStronglyLocallyMonotoneAt γ := by
  set f := cyclicArc γ
  set v := deriv f 0
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hderiv
  obtain ⟨U, hU_nhds, hU_cd⟩ := hc1.contDiffOn le_rfl (by simp)
  rcases Metric.mem_nhds_iff.mp hU_nhds with ⟨δ, hδpos, hδU⟩
  have hcontAt0 : ContinuousAt (deriv f) 0 :=
    ((hU_cd.mono hδU).continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
      0 (Metric.mem_ball_self hδpos)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδpos))
  rcases Metric.continuousAt_iff.mp hcontAt0 (‖v‖ / 4) (by positivity) with ⟨η, hηpos, hη⟩
  set ε : ℝ := min (min δ η) (1 / 4)
  have hεpos : 0 < ε := lt_min (lt_min hδpos hηpos) (by norm_num)
  have hεhalf : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεδ : ε ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hεη : ε ≤ η := le_trans (min_le_left _ _) (min_le_right _ _)
  have hdiff : ∀ u ∈ Set.Ioo (-ε) ε, DifferentiableAt ℝ f u := fun u hu ↦ by
    have hu_ball : u ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hu.1, hεδ], by linarith [hu.2, hεδ]⟩
    exact ((hU_cd.mono hδU) u hu_ball).differentiableWithinAt one_ne_zero
      |>.differentiableAt (Metric.isOpen_ball.mem_nhds hu_ball)
  set g : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ f u - u • v
  have hg_diff : ∀ u ∈ Set.Ioo (-ε) ε, DifferentiableAt ℝ g u := fun u hu ↦
    (hdiff u hu).sub ((hasDerivAt_id u).smul_const v).differentiableAt
  have hg_deriv_le : ∀ u ∈ Set.Ioo (-ε) ε, ‖deriv g u‖ ≤ ‖v‖ / 4 := fun u hu ↦ by
    have hsub : HasDerivAt g (deriv f u - (1 : ℝ) • v) u :=
      HasDerivAt.fun_sub (hdiff u hu).hasDerivAt (HasDerivAt.smul_const (hasDerivAt_id u) v)
    rw [one_smul] at hsub
    rw [hsub.deriv]
    exact (hη (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hu.1, hεη],
      by linarith [hu.2, hεη]⟩)).le
  have hmvi : ∀ u₁ ∈ Set.Ioo (-ε) ε, ∀ u₂ ∈ Set.Ioo (-ε) ε, u₁ ≤ u₂ →
      ‖(f u₂ - f u₁) - (u₂ - u₁) • v‖ ≤ (‖v‖ / 4) * (u₂ - u₁) := fun u₁ hu₁ u₂ hu₂ hu₁₂ ↦ by
    have hle := (convex_Ioo (-ε) ε).norm_image_sub_le_of_norm_deriv_le hg_diff hg_deriv_le hu₁ hu₂
    have hg_eq : g u₂ - g u₁ = (f u₂ - f u₁) - (u₂ - u₁) • v := by simp only [g, sub_smul]; abel
    rwa [hg_eq, Real.norm_of_nonneg (sub_nonneg.mpr hu₁₂)] at hle
  refine ⟨ε, ⟨hεpos, hεhalf⟩, ?_⟩
  rintro p ⟨⟨u_p, hu_p, rfl⟩, hp_ne⟩
  have hf0 : f 0 = γ 0 := cyclicArc_zero γ
  have hu_p_ne : u_p ≠ 0 := fun h0 ↦ hp_ne (by change f u_p ∈ {γ 0}; rw [h0, hf0]; rfl)
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hεpos, hεpos⟩
  have hp_norm_pos : 0 < ‖f u_p - γ 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp_ne)
  set c : ℝ := |u_p|
  have hc_pos : 0 < c := abs_pos.mpr hu_p_ne
  set w : EuclideanSpace ℝ (Fin n) := c⁻¹ • (f u_p - γ 0)
  have hcw : f u_p - γ 0 = c • w := (smul_inv_smul₀ hc_pos.ne' _).symm
  have hproj_diff : ∀ u₁ u₂ : ℝ, axisProj (γ 0) (f u_p) (f u₂) - axisProj (γ 0) (f u_p) (f u₁) =
      (‖f u_p - γ 0‖⁻¹ * c) * ⟪f u₂ - f u₁, w⟫_ℝ := fun u₁ u₂ ↦ by
    rw [axisProj_sub, hcw, smul_smul, inner_smul_right]
  have hscale : 0 ≤ ‖f u_p - γ 0‖⁻¹ * c := (mul_pos (inv_pos.mpr hp_norm_pos) hc_pos).le
  rcases lt_or_gt_of_ne hu_p_ne with hu_neg | hu_pos
  · right; intro u₁ hu₁ u₂ hu₂ hu₁₂
    have hc_eq : c = -u_p := abs_of_neg hu_neg
    have hw_err : ‖(-w) - v‖ ≤ ‖v‖ / 4 := by
      have hm0 := hmvi u_p hu_p 0 h0mem hu_neg.le
      have hsub' : (f 0 - f u_p) - (0 - u_p) • v = c • ((-w) - v) := by
        rw [hf0, smul_sub, smul_neg, ← hcw, hc_eq]; simp only [zero_sub, neg_smul]; abel
      rw [hsub', norm_smul, Real.norm_of_nonneg hc_pos.le, zero_sub, ← hc_eq] at hm0
      exact (mul_le_mul_iff_right₀ hc_pos).mp (by linarith)
    have hdiff_neg := inner_nonneg_of_mvi_approx hvpos hw_err hu₁₂ (hmvi u₁ hu₁ u₂ hu₂ hu₁₂)
    have hdiff_in : ⟪f u₂ - f u₁, w⟫_ℝ ≤ 0 := by rw [inner_neg_right] at hdiff_neg; linarith
    linarith [hproj_diff u₁ u₂, mul_nonpos_of_nonneg_of_nonpos hscale hdiff_in]
  · left; intro u₁ hu₁ u₂ hu₂ hu₁₂
    have hc_eq : c = u_p := abs_of_pos hu_pos
    have hw_err : ‖w - v‖ ≤ ‖v‖ / 4 := by
      have hm := hmvi 0 h0mem u_p hu_p hu_pos.le
      rw [hf0, sub_zero, show (f u_p - γ 0) - u_p • v = c • (w - v) by rw [hcw, hc_eq, smul_sub],
        ← hc_eq, norm_smul, Real.norm_of_nonneg hc_pos.le] at hm
      exact (mul_le_mul_iff_right₀ hc_pos).mp (by linarith)
    have hdiff_in := inner_nonneg_of_mvi_approx hvpos hw_err hu₁₂ (hmvi u₁ hu₁ u₂ hu₂ hu₁₂)
    linarith [hproj_diff u₁ u₂, mul_nonneg hscale hdiff_in]

/-- Set-level corollary of `isStronglyLocallyMonotoneAt_of_contDiffAt`: a Jordan parametrization
`γ` that is $C^1$ at `0` with nonzero derivative yields a strongly locally monotone Jordan curve
at `γ 0`. -/
theorem isStronglyLocallyMonotoneCurveAt_of_contDiffAt {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1))
    (hc1 : ContDiffAt ℝ 1 (cyclicArc γ) 0) (hderiv : deriv (cyclicArc γ) 0 ≠ 0) :
    IsStronglyLocallyMonotoneCurveAt (γ '' Set.Icc 0 1) (γ 0) :=
  ⟨γ, hcont, hclosed, hinj, rfl, rfl, isStronglyLocallyMonotoneAt_of_contDiffAt hc1 hderiv⟩

end StronglyLocallyMonotone

/-! ### Concrete 2D and non-planar 3D Jordan curve witnesses -/

section ConcreteCurves

/-- Standard planar unit circle parametrization `t ↦ (cos (2πt), sin (2πt))`. -/
noncomputable def unitCircleParam (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

/-- Definitional unfolding of `unitCircleParam`. -/
theorem unitCircleParam_def (t : ℝ) :
    unitCircleParam t = !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by rfl

@[simp, grind =]
theorem unitCircleParam_apply_zero (t : ℝ) :
    unitCircleParam t 0 = Real.cos (2 * Real.pi * t) := by rfl

@[simp, grind =]
theorem unitCircleParam_apply_one (t : ℝ) :
    unitCircleParam t 1 = Real.sin (2 * Real.pi * t) := by rfl

@[simp]
theorem unitCircleParam_zero : unitCircleParam 0 = !₂[1, 0] := by ext i; fin_cases i <;> simp

@[simp]
theorem unitCircleParam_one : unitCircleParam 1 = !₂[1, 0] := by ext i; fin_cases i <;> simp

theorem unitCircleParam_add_one (t : ℝ) : unitCircleParam (t + 1) = unitCircleParam t := by
  ext i; fin_cases i
  · simp [mul_add, Real.cos_add_two_pi]
  · simp [mul_add, Real.sin_add_two_pi]

@[simp]
theorem cyclicArc_unitCircleParam : cyclicArc unitCircleParam = unitCircleParam := by
  ext u i; rw [cyclicArc_def]; split_ifs with hu
  · rw [unitCircleParam_add_one]
  · rfl

theorem continuous_unitCircleParam : Continuous unitCircleParam := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> fun_prop

private lemma unit_circle_injOn_Ico_aux {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1)
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hcos : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t))
    (hsin : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t)) : s = t := by
  have hexp : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) := by
    apply Circle.ext; apply Complex.ext
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re, hcos]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im, hsin]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
  have hst : s = t + m := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  have hm0 : m = 0 := by
    have hm1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hs.1, ht.2] : (-1 : ℝ) < m)
    have hm2 : m < (1 : ℤ) := by exact_mod_cast (by linarith [hs.2, ht.1] : (m : ℝ) < 1)
    omega
  subst hm0; simpa using hst

theorem injOn_unitCircleParam : Set.InjOn unitCircleParam (Set.Ico 0 1) := fun _ hs _ ht hst ↦
  unit_circle_injOn_Ico_aux hs ht
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst)
    (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst)

theorem isJordanCurve_unitCircleParam :
    TauCeti.IsJordanCurve (unitCircleParam '' Set.Icc 0 1) :=
  TauCeti.isJordanCurve_image_Icc zero_lt_one continuous_unitCircleParam.continuousOn
    (by simp) injOn_unitCircleParam

theorem contDiff_unitCircleParam : ContDiff ℝ 1 unitCircleParam := by
  change ContDiff ℝ 1 ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ∘
    fun t : ℝ ↦ ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
  refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

theorem deriv_unitCircleParam_zero : deriv unitCircleParam 0 = !₂[0, 2 * Real.pi] := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 0 := by
    simpa using ((hasDerivAt_id 0).const_mul (2 * Real.pi)).cos
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) (2 * Real.pi) 0 := by
    simpa using ((hasDerivAt_id 0).const_mul (2 * Real.pi)).sin
  have hpi : HasDerivAt (fun t : ℝ ↦ ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
      ![0, 2 * Real.pi] 0 := hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> assumption
  have hd : HasDerivAt unitCircleParam !₂[0, 2 * Real.pi] 0 :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      0 hpi
  exact hd.deriv

/-- The planar unit circle `unitCircleParam` is strongly locally monotone at `!₂[1, 0]`. -/
theorem isStronglyLocallyMonotoneAt_unitCircleParam :
    IsStronglyLocallyMonotoneAt unitCircleParam := by
  refine isStronglyLocallyMonotoneAt_of_contDiffAt ?_ ?_
  · rw [cyclicArc_unitCircleParam]; exact contDiff_unitCircleParam.contDiffAt
  · rw [cyclicArc_unitCircleParam, deriv_unitCircleParam_zero]
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    linarith [Real.pi_pos]

/-- Non-planar 3D Jordan curve `t ↦ (cos (2πt), sin (2πt), sin (4πt))` in `ℝ³`. -/
noncomputable def twistedCircle3D (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), Real.sin (4 * Real.pi * t)]

/-- Definitional unfolding of `twistedCircle3D`. -/
theorem twistedCircle3D_def (t : ℝ) :
    twistedCircle3D t =
      !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), Real.sin (4 * Real.pi * t)] := by
  rfl

@[simp, grind =]
theorem twistedCircle3D_apply_zero (t : ℝ) :
    twistedCircle3D t 0 = Real.cos (2 * Real.pi * t) := by rfl

@[simp, grind =]
theorem twistedCircle3D_apply_one (t : ℝ) :
    twistedCircle3D t 1 = Real.sin (2 * Real.pi * t) := by rfl

@[simp, grind =]
theorem twistedCircle3D_apply_two (t : ℝ) :
    twistedCircle3D t 2 = Real.sin (4 * Real.pi * t) := by rfl

@[simp]
theorem twistedCircle3D_zero : twistedCircle3D 0 = !₂[1, 0, 0] := by ext i; fin_cases i <;> simp

@[simp]
theorem twistedCircle3D_one : twistedCircle3D 1 = !₂[1, 0, 0] := by
  ext i; fin_cases i <;> simp
  simp [show (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi]

theorem twistedCircle3D_add_one (t : ℝ) : twistedCircle3D (t + 1) = twistedCircle3D t := by
  ext i; fin_cases i
  · simp [mul_add, Real.cos_add_two_pi]
  · simp [mul_add, Real.sin_add_two_pi]
  · have h4 : 4 * Real.pi * (t + 1) = 4 * Real.pi * t + 2 * Real.pi + 2 * Real.pi := by ring
    simp [h4, Real.sin_add_two_pi]

@[simp]
theorem cyclicArc_twistedCircle3D : cyclicArc twistedCircle3D = twistedCircle3D := by
  ext u i; rw [cyclicArc_def]; split_ifs with hu
  · rw [twistedCircle3D_add_one]
  · rfl

theorem continuous_twistedCircle3D : Continuous twistedCircle3D := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> fun_prop

theorem injOn_twistedCircle3D : Set.InjOn twistedCircle3D (Set.Ico 0 1) := fun _ hs _ ht hst ↦
  unit_circle_injOn_Ico_aux hs ht
    (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hst)
    (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hst)

theorem isJordanCurve_twistedCircle3D :
    TauCeti.IsJordanCurve (twistedCircle3D '' Set.Icc 0 1) :=
  TauCeti.isJordanCurve_image_Icc zero_lt_one continuous_twistedCircle3D.continuousOn
    (by simp) injOn_twistedCircle3D

/-- The twisted circle `twistedCircle3D` is genuinely non-planar: its range spans all of `ℝ³`. -/
theorem affineSpan_range_twistedCircle3D :
    affineSpan ℝ (Set.range twistedCircle3D) = ⊤ := by
  rw [eq_top_iff]; intro x _
  set p0 := twistedCircle3D 0; set p1 := twistedCircle3D (1 / 2)
  set p2 := twistedCircle3D (1 / 4); set p3 := twistedCircle3D (1 / 8)
  have hp0 : p0 = !₂[1, 0, 0] := twistedCircle3D_zero
  have hp1 : p1 = !₂[-1, 0, 0] := by
    ext i; fin_cases i
    · change Real.cos (2 * Real.pi * (1 / 2)) = -1
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    · change Real.sin (2 * Real.pi * (1 / 2)) = 0
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
    · change Real.sin (4 * Real.pi * (1 / 2)) = 0
      rw [show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sin_two_pi]
  have hp2 : p2 = !₂[0, 1, 0] := by
    ext i; fin_cases i
    · change Real.cos (2 * Real.pi * (1 / 4)) = 0
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    · change Real.sin (2 * Real.pi * (1 / 4)) = 1
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    · change Real.sin (4 * Real.pi * (1 / 4)) = 0
      rw [show 4 * Real.pi * (1 / 4 : ℝ) = Real.pi by ring, Real.sin_pi]
  have hp3 : p3 = !₂[Real.cos (Real.pi / 4), Real.sin (Real.pi / 4), 1] := by
    ext i; fin_cases i
    · change Real.cos (2 * Real.pi * (1 / 8)) = Real.cos (Real.pi / 4)
      rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring]
    · change Real.sin (2 * Real.pi * (1 / 8)) = Real.sin (Real.pi / 4)
      rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring]
    · change Real.sin (4 * Real.pi * (1 / 8)) = 1
      rw [show 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hmem0 : p0 ∈ affineSpan ℝ (Set.range twistedCircle3D) :=
    subset_affineSpan ℝ _ (Set.mem_range_self 0)
  set dir := (affineSpan ℝ (Set.range twistedCircle3D)).direction
  have hmem_dir : ∀ t : ℝ, twistedCircle3D t -ᵥ p0 ∈ dir := fun t ↦
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (Set.mem_range_self t)) hmem0
  have he0 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ dir := by
    rw [show (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) = (-1 / 2 : ℝ) • (p1 -ᵥ p0) by
      rw [hp0, hp1]; ext i; fin_cases i <;> simp [vsub_eq_sub]; norm_num]
    exact dir.smul_mem _ (hmem_dir (1 / 2))
  have he1 : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ dir := by
    rw [show (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) = (p2 -ᵥ p0) + !₂[1, 0, 0] by
      rw [hp0, hp2]; ext i; fin_cases i <;> simp [vsub_eq_sub]]
    exact dir.add_mem (hmem_dir (1 / 4)) he0
  have he2 : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ dir := by
    rw [show (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = (p3 -ᵥ p0) -
        ((Real.cos (Real.pi / 4) - 1) • !₂[1, 0, 0] + Real.sin (Real.pi / 4) • !₂[0, 1, 0]) by
      rw [hp0, hp3]; ext i; fin_cases i <;> simp [vsub_eq_sub]]
    exact dir.sub_mem (hmem_dir (1 / 8)) (dir.add_mem (dir.smul_mem _ he0) (dir.smul_mem _ he1))
  have hxv : x -ᵥ p0 ∈ dir := by
    rw [show x -ᵥ p0 = (x 0 - 1) • !₂[1, 0, 0] + x 1 • !₂[0, 1, 0] + x 2 • !₂[0, 0, 1] by
      ext i; fin_cases i <;> simp [hp0, vsub_eq_sub]]
    exact dir.add_mem (dir.add_mem (dir.smul_mem _ he0) (dir.smul_mem _ he1)) (dir.smul_mem _ he2)
  simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hxv hmem0

theorem contDiff_twistedCircle3D : ContDiff ℝ 1 twistedCircle3D := by
  change ContDiff ℝ 1 ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ∘
    fun t : ℝ ↦
      ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), Real.sin (4 * Real.pi * t)])
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i
  · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

theorem deriv_twistedCircle3D_zero :
    deriv twistedCircle3D 0 = !₂[0, 2 * Real.pi, 4 * Real.pi] := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) 0 0 := by
    simpa using ((hasDerivAt_id 0).const_mul (2 * Real.pi)).cos
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) (2 * Real.pi) 0 := by
    simpa using ((hasDerivAt_id 0).const_mul (2 * Real.pi)).sin
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sin (4 * Real.pi * t)) (4 * Real.pi) 0 := by
    simpa using ((hasDerivAt_id 0).const_mul (4 * Real.pi)).sin
  have hpi : HasDerivAt (fun t : ℝ ↦ ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t),
      Real.sin (4 * Real.pi * t)]) ![0, 2 * Real.pi, 4 * Real.pi] 0 :=
    hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> assumption
  have hd : HasDerivAt twistedCircle3D !₂[0, 2 * Real.pi, 4 * Real.pi] 0 :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      0 hpi
  exact hd.deriv

/-- The non-planar space Jordan curve `twistedCircle3D` is strongly locally monotone at
`!₂[1, 0, 0]`. -/
theorem isStronglyLocallyMonotoneAt_twistedCircle3D :
    IsStronglyLocallyMonotoneAt twistedCircle3D := by
  refine isStronglyLocallyMonotoneAt_of_contDiffAt ?_ ?_
  · rw [cyclicArc_twistedCircle3D]; exact contDiff_twistedCircle3D.contDiffAt
  · rw [cyclicArc_twistedCircle3D, deriv_twistedCircle3D_zero]
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    norm_num [Real.pi_ne_zero] at h1

/-- Set-level strong local monotonicity for `twistedCircle3D`. -/
theorem isStronglyLocallyMonotoneCurveAt_twistedCircle3D :
    IsStronglyLocallyMonotoneCurveAt (twistedCircle3D '' Set.Icc 0 1) !₂[1, 0, 0] :=
  ⟨twistedCircle3D, continuous_twistedCircle3D.continuousOn, by simp, injOn_twistedCircle3D, rfl,
    twistedCircle3D_zero, isStronglyLocallyMonotoneAt_twistedCircle3D⟩

end ConcreteCurves

end Papers.arxiv_2102_03953
