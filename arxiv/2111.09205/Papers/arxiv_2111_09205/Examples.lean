module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dorothy, Dipankar Maity, Daigo
   Shishika, Alexander Von Moll, "One Apollonius Circle is Enough for Many Pursuit-Evasion
   Games", arXiv:2111.09205, https://arxiv.org/abs/2111.09205. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2111_09205.Apollonius
public import Papers.arxiv_2111_09205.Kinematics

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Motivating Example 1: Pure-Pursuit Apollonius Leakage

Formalizes Motivating Example 1 from `arXiv:2111.09205` (Section 1.1 and
`figs/apollonius_leakage.tex`); Motivating Example 2 and Appendix A live in
`Papers.arxiv_2111_09205.TwoTargetExample`:

For a constant-heading evader `x_E(t) = x_{E,0} + (ν t) u` (`ν ∈ [0, 1)`, `‖u‖ = 1`),
pure pursuit `ẋ_P = (x_E - x_P) / ‖x_E - x_P‖` is analyzed via `r(t) = x_E(t) - x_P(t)` and
the exact first integral `‖r(t)‖ + ν ⟪r(t), u⟫ = ‖r₀‖ + ν ⟪r₀, u⟫ - (1 - ν²) t`. Using
`ODE.CompactExit` on `{w | w ≠ 0}`, we prove existence, uniqueness, and the exact capture
time `t_f(θ) = d (1 + ν cos θ) / (1 - ν²)` with capture radius `r_E(θ) = ν t_f(θ)`. Comparing
`r_E(θ)` against the initial Apollonius ray radius
`r_A(θ) = ν d (ν cos θ + √(1 - ν² sin² θ)) / (1 - ν²)` proves strict Apollonius leakage
(`r_A(θ) < r_E(θ)` for `sin θ ≠ 0`, in particular `θ ∈ (0, π)`), along with linear/point
target leakage witnesses and the benchmark from `figs/apollonius_leakage.tex`.

## Main declarations

* `vec2`, `perpVec2`, `headingVec`: planar coordinates and rotated unit headings on `ℝ²`.
* `constHeadingEvader`, `IsPurePursuitSol`, `purePursuitCaptureTimeOfInner`,
  `purePursuitCaptureTime`, `purePursuitCaptureRadius`, `pure_pursuit_first_integral`,
  `exists_isPurePursuitSol`, `pure_pursuit_capture_time`, `pure_pursuit_capture_time_angle`.
* `apRadiusAlongRay`, `ray_mem_apCircle_iff`, `ray_mem_apDisk_iff`,
  `apRadiusAlongRay_lt_purePursuitCaptureRadius`, `pure_pursuit_capture_not_mem_apDisk`,
  `target_leakage_witness`, `target_leakage_midpoint_witness`, `ex1_figure_benchmark`.

## Source correspondence

* `Sections/Introduction.tex` (``) and
  `figs/apollonius_leakage.tex`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2111_09205

/-! ### Section 1: Planar Coordinates and Rotated Unit Headings -/

section PlanarCoords

/-- Planar vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `vec2`. -/
theorem vec2_def (x y : ℝ) : vec2 x y = WithLp.toLp 2 ![x, y] :=
  rfl

/-- First coordinate of `vec2 x y`. -/
@[simp, grind =]
theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl

/-- Second coordinate of `vec2 x y`. -/
@[simp, grind =]
theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

/-- Coordinate extensionality for planar vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem vec2_ext_iff {u v : EuclideanSpace ℝ (Fin 2)} : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> assumption⟩

/-- Every vector in `EuclideanSpace ℝ (Fin 2)` equals `vec2 (v 0) (v 1)`. -/
theorem eq_vec2 (v : EuclideanSpace ℝ (Fin 2)) : v = vec2 (v 0) (v 1) :=
  vec2_ext_iff.mpr ⟨rfl, rfl⟩

/-- Zero vector in `vec2` coordinates. -/
@[simp]
theorem vec2_zero_zero : vec2 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) :=
  vec2_ext_iff.mpr ⟨rfl, rfl⟩

/-- Addition of `vec2` vectors. -/
theorem vec2_add (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) :=
  vec2_ext_iff.mpr ⟨rfl, rfl⟩

/-- Subtraction of `vec2` vectors. -/
theorem vec2_sub (x₁ y₁ x₂ y₂ : ℝ) : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) :=
  vec2_ext_iff.mpr ⟨rfl, rfl⟩

/-- Scalar multiplication of a `vec2` vector. -/
theorem vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) :=
  vec2_ext_iff.mpr ⟨rfl, rfl⟩

/-- Squared Euclidean norm of `vec2 x y`. -/
theorem norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Euclidean norm of `vec2 x y`. -/
theorem norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 x y)), norm_sq_vec2]

/-- Euclidean inner product of two `vec2` vectors. -/
theorem inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) : ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Euclidean inner product of arbitrary vectors in `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  conv_lhs => rw [eq_vec2 u, eq_vec2 v, inner_vec2]

/-- Squared Euclidean norm of an arbitrary vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  conv_lhs => rw [eq_vec2 v, norm_sq_vec2]

/-- Normalized vertical vector `vec2 0 r` equals `vec2 0 1` for `0 < r`. -/
theorem unitVec_vec2_zero_pos {r : ℝ} (hr : 0 < r) : unitVec (vec2 0 r) = vec2 0 1 := by
  rw [unitVec_def, norm_vec2, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hr.le, vec2_smul,
    mul_zero, inv_mul_cancel₀ hr.ne']

/-- Normalized horizontal vector `vec2 r 0` equals `vec2 1 0` for `0 < r`. -/
theorem unitVec_vec2_pos_zero {r : ℝ} (hr : 0 < r) : unitVec (vec2 r 0) = vec2 1 0 := by
  rw [unitVec_def, norm_vec2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le, vec2_smul,
    inv_mul_cancel₀ hr.ne', mul_zero]

/-- Counterclockwise quarter-turn rotation `(-v₁, v₀)` in `EuclideanSpace ℝ (Fin 2)`. -/
def perpVec2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := vec2 (-(v 1)) (v 0)

/-- Definitional unfolding of `perpVec2`. -/
theorem perpVec2_def (v : EuclideanSpace ℝ (Fin 2)) : perpVec2 v = vec2 (-(v 1)) (v 0) := rfl

/-- Norm preservation under `perpVec2`. -/
theorem norm_perpVec2 (v : EuclideanSpace ℝ (Fin 2)) : ‖perpVec2 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), perpVec2_def, norm_sq_vec2, norm_sq_fin2]; ring

/-- Orthogonality `⟪v, perpVec2 v⟫ = 0`. -/
theorem inner_self_perpVec2 (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, perpVec2 v⟫ = 0 := by
  rw [inner_fin2, perpVec2_def, vec2_zero, vec2_one]; ring

/-- Unit heading rotated by angle `θ` from a planar unit direction `rhat`. -/
def headingVec (rhat : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • rhat + Real.sin θ • perpVec2 rhat

/-- Definitional unfolding of `headingVec`. -/
theorem headingVec_def (rhat : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    headingVec rhat θ = Real.cos θ • rhat + Real.sin θ • perpVec2 rhat := rfl

/-- For any unit vector `rhat` in `ℝ²`, `headingVec rhat θ` has unit norm. -/
theorem norm_headingVec {rhat : EuclideanSpace ℝ (Fin 2)} (hr : ‖rhat‖ = 1) (θ : ℝ) :
    ‖headingVec rhat θ‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, headingVec_def, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, hr, norm_perpVec2, hr, mul_one, mul_one, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_self_perpVec2]
  nlinarith [Real.cos_sq_add_sin_sq θ]

/-- Inner product `⟪rhat, headingVec rhat θ⟫ = Real.cos θ` when `‖rhat‖ = 1`. -/
theorem inner_headingVec {rhat : EuclideanSpace ℝ (Fin 2)} (hr : ‖rhat‖ = 1) (θ : ℝ) :
    ⟪rhat, headingVec rhat θ⟫ = Real.cos θ := by
  rw [headingVec_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hr, inner_self_perpVec2]
  ring

/-- Along `rhat = vec2 1 0`, `headingVec rhat θ = vec2 (cos θ) (sin θ)`. -/
theorem headingVec_vec2_one_zero (θ : ℝ) :
    headingVec (vec2 1 0) θ = vec2 (Real.cos θ) (Real.sin θ) := by
  rw [headingVec_def, perpVec2_def, vec2_one, vec2_zero, neg_zero, vec2_smul, vec2_smul, vec2_add]
  ext i; fin_cases i <;> simp

end PlanarCoords

/-! ### Section 2: Pure-Pursuit ODE, Existence, Uniqueness, and Exact Capture Time -/

section PurePursuit

variable {E : Type*} [NormedAddCommGroup E]

/-- Constant-heading evader trajectory `x_E(t) = x_{E,0} + (ν t) • u` at speed `ν` along `u`. -/
def constHeadingEvader [NormedSpace ℝ E] (xE₀ : E) (ν : ℝ) (u : E) (t : ℝ) : E :=
  xE₀ + (ν * t) • u

/-- Defining equality for `constHeadingEvader`. -/
theorem constHeadingEvader_def [NormedSpace ℝ E] (xE₀ : E) (ν : ℝ) (u : E) (t : ℝ) :
    constHeadingEvader xE₀ ν u t = xE₀ + (ν * t) • u := rfl

/-- At `t = 0`, `constHeadingEvader xE₀ ν u 0 = xE₀`. -/
@[simp, grind =]
theorem constHeadingEvader_zero [NormedSpace ℝ E] (xE₀ : E) (ν : ℝ) (u : E) :
    constHeadingEvader xE₀ ν u 0 = xE₀ := by simp [constHeadingEvader_def]

/-- Two-sided derivative `HasDerivAt (constHeadingEvader xE₀ ν u) (ν • u) t`. -/
theorem hasDerivAt_constHeadingEvader [NormedSpace ℝ E] (xE₀ : E) (ν : ℝ) (u : E) (t : ℝ) :
    HasDerivAt (constHeadingEvader xE₀ ν u) (ν • u) t := by
  have hd := (((hasDerivAt_id t).const_mul ν).smul_const u).const_add xE₀
  simp only [id_eq, mul_one] at hd
  exact hd

/-- Right/interval derivative of `constHeadingEvader`. -/
theorem hasDerivWithinAt_constHeadingEvader [NormedSpace ℝ E] (xE₀ : E) (ν : ℝ) (u : E)
    (S : Set ℝ) (t : ℝ) : HasDerivWithinAt (constHeadingEvader xE₀ ν u) (ν • u) S t :=
  (hasDerivAt_constHeadingEvader xE₀ ν u t).hasDerivWithinAt

/-- When `0 ≤ ν` and `‖u‖ ≤ 1`, `constHeadingEvader xE₀ ν u` is an admissible simple-motion
evader curve with speed bound `ν`. -/
theorem isSimpleMotionCurve_constHeadingEvader [NormedSpace ℝ E] (xE₀ : E) {ν : ℝ} (hν : 0 ≤ ν)
    {u : E} (hu : ‖u‖ ≤ 1) : IsSimpleMotionCurve xE₀ 0 ν (constHeadingEvader xE₀ ν u) := by
  refine ⟨constHeadingEvader_zero xE₀ ν u, fun s _ t _ ↦ ?_⟩
  rw [constHeadingEvader_def, constHeadingEvader_def,
    show xE₀ + (ν * t) • u - (xE₀ + (ν * s) • u) = (ν * (t - s)) • u by module,
    norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hν]
  calc ν * |t - s| * ‖u‖ ≤ ν * |t - s| * 1 := by gcongr
    _ = ν * |t - s| := mul_one _

/-- When `0 ≤ ν` and `‖u‖ ≤ 1` in a Banach space, `constHeadingEvader xE₀ ν u` is a
Carathéodory control trajectory with constant velocity `ν • u`. -/
theorem isControlTrajectory_constHeadingEvader [NormedSpace ℝ E] [CompleteSpace E]
    (xE₀ : E) {ν : ℝ} (hν : 0 ≤ ν) {u : E} (hu : ‖u‖ ≤ 1) :
    IsControlTrajectory xE₀ 0 (fun _ ↦ ν • u) ν (constHeadingEvader xE₀ ν u) := by
  intro T _
  refine ⟨intervalIntegrable_const, Eventually.of_forall fun _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hν]; exact mul_le_of_le_one_right hν hu
  · rw [constHeadingEvader_def, intervalIntegral.integral_const, sub_zero, smul_smul, mul_comm]

/-- A trajectory `xP : ℝ → E` is a **pure-pursuit solution** starting at `xP₀` against an evader
trajectory `xE` with capture time `tCapture` if `0 < tCapture`, `xP` is a unit-speed simple-motion
curve on `[0, ∞)`, `xP` avoids `xE` and solves `ẋ_P = unitVec (x_E - x_P)` on `[0, tCapture)`,
and capture occurs at `xP tCapture = xE tCapture`. -/
def IsPurePursuitSol [NormedSpace ℝ E] (xP₀ : E) (xE : ℝ → E) (tCapture : ℝ) (xP : ℝ → E) : Prop :=
  0 < tCapture ∧ IsSimpleMotionCurve xP₀ 0 1 xP ∧
  (∀ t ∈ Ico 0 tCapture,
    xP t ≠ xE t ∧ HasDerivWithinAt xP (unitVec (xE t - xP t)) (Ico 0 tCapture) t) ∧
  xP tCapture = xE tCapture

/-- Defining equality for `IsPurePursuitSol`. -/
theorem isPurePursuitSol_def [NormedSpace ℝ E] (xP₀ : E) (xE : ℝ → E) (tCapture : ℝ)
    (xP : ℝ → E) : IsPurePursuitSol xP₀ xE tCapture xP = (0 < tCapture ∧
      IsSimpleMotionCurve xP₀ 0 1 xP ∧ (∀ t ∈ Ico 0 tCapture, xP t ≠ xE t ∧
        HasDerivWithinAt xP (unitVec (xE t - xP t)) (Ico 0 tCapture) t) ∧
      xP tCapture = xE tCapture) := rfl

/-- Unfolding equivalence for `IsPurePursuitSol`. -/
@[simp, grind =]
theorem isPurePursuitSol_iff [NormedSpace ℝ E] (xP₀ : E) (xE : ℝ → E) (tCapture : ℝ)
    (xP : ℝ → E) : IsPurePursuitSol xP₀ xE tCapture xP ↔ 0 < tCapture ∧
      IsSimpleMotionCurve xP₀ 0 1 xP ∧ (∀ t ∈ Ico 0 tCapture, xP t ≠ xE t ∧
        HasDerivWithinAt xP (unitVec (xE t - xP t)) (Ico 0 tCapture) t) ∧
      xP tCapture = xE tCapture := Iff.rfl

namespace IsPurePursuitSol
variable [NormedSpace ℝ E] {xP₀ : E} {xE : ℝ → E} {tCapture : ℝ} {xP : ℝ → E}
theorem pos (hx : IsPurePursuitSol xP₀ xE tCapture xP) : 0 < tCapture := hx.1
theorem isSimpleMotionCurve (hx : IsPurePursuitSol xP₀ xE tCapture xP) :
    IsSimpleMotionCurve xP₀ 0 1 xP := hx.2.1
theorem apply_zero (hx : IsPurePursuitSol xP₀ xE tCapture xP) : xP 0 = xP₀ :=
  hx.isSimpleMotionCurve.apply_init
theorem ne_of_mem_Ico (hx : IsPurePursuitSol xP₀ xE tCapture xP) {t : ℝ}
    (ht : t ∈ Ico 0 tCapture) : xP t ≠ xE t := (hx.2.2.1 t ht).1
theorem hasDerivWithinAt (hx : IsPurePursuitSol xP₀ xE tCapture xP) {t : ℝ}
    (ht : t ∈ Ico 0 tCapture) :
    HasDerivWithinAt xP (unitVec (xE t - xP t)) (Ico 0 tCapture) t := (hx.2.2.1 t ht).2
theorem capture_eq (hx : IsPurePursuitSol xP₀ xE tCapture xP) :
    xP tCapture = xE tCapture := hx.2.2.2
end IsPurePursuitSol

private lemma lipschitzOnWith_one_Icc_of_Ico {T : ℝ} (hT : 0 < T)
    {x : ℝ → E} (hcont : ContinuousWithinAt x (Ico 0 T) T)
    (hlip : LipschitzOnWith 1 x (Ico 0 T)) : LipschitzOnWith 1 x (Icc 0 T) := by
  have hlt : Tendsto x (𝓝[<] T) (𝓝 (x T)) :=
    hcont.tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Ico_mem_nhdsLT hT)))
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  rw [NNReal.coe_one, one_mul]
  suffices h : ∀ u ∈ Icc 0 T, ∀ v ∈ Icc 0 T, u ≤ v → dist (x u) (x v) ≤ dist u v by
    rcases le_total a b with hab | hba
    · exact h a ha b hb hab
    · rw [dist_comm, dist_comm a b]; exact h b hb a ha hba
  intro u hu v hv _
  rcases eq_or_lt_of_le hu.2 with hu_eq | hu_lt
  · have hv_eq : v = T := le_antisymm hv.2 (hu_eq ▸ hu.2 |> fun _ ↦ by linarith)
    rw [hu_eq, hv_eq, dist_self, dist_self]
  · rcases eq_or_lt_of_le hv.2 with hv_eq | hv_lt
    · have h1 : Tendsto (fun s ↦ dist (x u) (x s)) (𝓝[<] T) (𝓝 (dist (x u) (x T))) :=
        tendsto_const_nhds.dist hlt
      have h2 : Tendsto (fun s ↦ dist u s) (𝓝[<] T) (𝓝 (dist u T)) :=
        (continuous_const.dist continuous_id).continuousWithinAt.tendsto
      have hev : ∀ᶠ s in 𝓝[<] T, dist (x u) (x s) ≤ dist u s := by
        filter_upwards [Ico_mem_nhdsLT hT] with s hs
        simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul u ⟨hu.1, hu_lt⟩ s hs
      simpa only [hv_eq] using le_of_tendsto_of_tendsto h1 h2 hev
    · simpa only [NNReal.coe_one, one_mul] using
        hlip.dist_le_mul u ⟨hu.1, hu_lt⟩ v ⟨hv.1, hv_lt⟩

private lemma isSimpleMotionCurve_const_tail {x₀ xT : E} {T : ℝ} (hT : 0 < T)
    {x : ℝ → E} (hx0 : x 0 = x₀) (hlip : LipschitzOnWith 1 x (Icc 0 T))
    (htail : ∀ τ, T ≤ τ → x τ = xT) : IsSimpleMotionCurve x₀ 0 1 x := by
  refine ⟨hx0, fun s hs t ht ↦ ?_⟩
  wlog hst : s ≤ t generalizing s t
  · simpa only [norm_sub_rev, abs_sub_comm] using this t ht s hs (le_of_not_ge hst)
  have h1 : ∀ a b : ℝ, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → ‖x b - x a‖ ≤ b - a := by
    intro a b ha hb hab
    have hd := hlip.dist_le_mul b hb a ha
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
      at hd
    exact hd
  rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hst)]
  rcases le_total t T with htT | hTt
  · exact h1 s t ⟨hs, hst.trans htT⟩ ⟨ht, htT⟩ hst
  · rcases le_total s T with hsT | hTs
    · rw [htail t hTt, ← htail T le_rfl]
      exact (h1 s T ⟨hs, hsT⟩ ⟨hT.le, le_rfl⟩ hsT).trans (by linarith)
    · rw [htail s hTs, htail t hTt, sub_self, norm_zero]
      exact sub_nonneg.mpr hst

section InnerCapture

variable [InnerProductSpace ℝ E]

/-- Coordinate-free pure-pursuit capture time `(‖r₀‖ + ν ⟪r₀, u⟫) / (1 - ν²)` against a
constant-heading evader along unit direction `u` with initial offset `r₀ = x_{E,0} - x_{P,0}`. -/
def purePursuitCaptureTimeOfInner (ν : ℝ) (r₀ u : E) : ℝ :=
  (‖r₀‖ + ν * ⟪r₀, u⟫) / (1 - ν ^ 2)

/-- Polar-angle pure-pursuit capture time `t_f(θ) = d (1 + ν cos θ) / (1 - ν²)`. -/
def purePursuitCaptureTime (ν d θ : ℝ) : ℝ :=
  d * (1 + ν * Real.cos θ) / (1 - ν ^ 2)

/-- Polar-angle pure-pursuit capture distance `r_E(θ) = ν d (1 + ν cos θ) / (1 - ν²)`. -/
def purePursuitCaptureRadius (ν d θ : ℝ) : ℝ :=
  ν * d * (1 + ν * Real.cos θ) / (1 - ν ^ 2)

/-- Definitional unfolding of `purePursuitCaptureTimeOfInner`. -/
theorem purePursuitCaptureTimeOfInner_def (ν : ℝ) (r₀ u : E) :
    purePursuitCaptureTimeOfInner ν r₀ u = (‖r₀‖ + ν * ⟪r₀, u⟫) / (1 - ν ^ 2) := rfl

/-- Definitional unfolding of `purePursuitCaptureTime`. -/
theorem purePursuitCaptureTime_def (ν d θ : ℝ) :
    purePursuitCaptureTime ν d θ = d * (1 + ν * Real.cos θ) / (1 - ν ^ 2) := rfl

/-- Definitional unfolding of `purePursuitCaptureRadius`. -/
theorem purePursuitCaptureRadius_def (ν d θ : ℝ) :
    purePursuitCaptureRadius ν d θ = ν * d * (1 + ν * Real.cos θ) / (1 - ν ^ 2) := rfl

/-- Relation `r_E(θ) = ν t_f(θ)` between capture distance and capture time. -/
theorem purePursuitCaptureRadius_eq_mul_captureTime (ν d θ : ℝ) :
    purePursuitCaptureRadius ν d θ = ν * purePursuitCaptureTime ν d θ := by
  rw [purePursuitCaptureRadius_def, purePursuitCaptureTime_def]; ring

/-- Matching the coordinate-free capture time with `purePursuitCaptureTime ν d θ`. -/
theorem purePursuitCaptureTimeOfInner_eq {ν d θ : ℝ} {r₀ u : E} (hd : ‖r₀‖ = d)
    (hcos : ⟪unitVec r₀, u⟫ = Real.cos θ) :
    purePursuitCaptureTimeOfInner ν r₀ u = purePursuitCaptureTime ν d θ := by
  rw [purePursuitCaptureTimeOfInner_def, purePursuitCaptureTime_def]
  conv_lhs => enter [1, 2, 2]; rw [← norm_smul_unitVec r₀, real_inner_smul_left, hcos, hd]
  rw [hd]; ring

private lemma one_sub_mul_norm_le_inner_add {ν : ℝ} (hν₀ : 0 ≤ ν) {u : E} (hu : ‖u‖ = 1)
    (r : E) : (1 - ν) * ‖r‖ ≤ ‖r‖ + ν * ⟪r, u⟫ := by
  have hcs : |⟪r, u⟫| ≤ ‖r‖ := by simpa [hu] using abs_real_inner_le_norm r u
  nlinarith [(abs_le.mp hcs).1]

/-- Positivity of `purePursuitCaptureTimeOfInner` for `ν ∈ [0, 1)`, `r₀ ≠ 0`, and `‖u‖ = 1`. -/
theorem purePursuitCaptureTimeOfInner_pos {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {r₀ u : E}
    (hr₀ : r₀ ≠ 0) (hu : ‖u‖ = 1) : 0 < purePursuitCaptureTimeOfInner ν r₀ u :=
  div_pos (lt_of_lt_of_le (mul_pos (sub_pos.mpr hν₁) (norm_pos_iff.mpr hr₀))
    (one_sub_mul_norm_le_inner_add hν₀ hu r₀)) (one_sub_sq_pos hν₀ hν₁)

/-- Positivity of `purePursuitCaptureTime ν d θ` for `ν ∈ [0, 1)` and `d > 0`. -/
theorem purePursuitCaptureTime_pos {ν d : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (hd : 0 < d) (θ : ℝ) :
    0 < purePursuitCaptureTime ν d θ := by
  rw [purePursuitCaptureTime_def]
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  exact div_pos (mul_pos hd (by nlinarith)) (one_sub_sq_pos hν₀ hν₁)

/-- Positivity of `purePursuitCaptureRadius ν d θ` for `ν ∈ (0, 1)` and `d > 0`. -/
theorem purePursuitCaptureRadius_pos {ν d : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hd : 0 < d) (θ : ℝ) :
    0 < purePursuitCaptureRadius ν d θ := by
  rw [purePursuitCaptureRadius_eq_mul_captureTime]
  exact mul_pos hν₀ (purePursuitCaptureTime_pos hν₀.le hν₁ hd θ)

/-- At `t = purePursuitCaptureTime ν d θ`, the constant-heading evader stands at
`xE₀ + (purePursuitCaptureRadius ν d θ) • u`. -/
theorem constHeadingEvader_at_captureTime (xE₀ : E) (ν d θ : ℝ) (u : E) :
    constHeadingEvader xE₀ ν u (purePursuitCaptureTime ν d θ) =
      xE₀ + (purePursuitCaptureRadius ν d θ) • u := by
  rw [constHeadingEvader_def, purePursuitCaptureRadius_eq_mul_captureTime]

private lemma locallyLipschitzOn_relPursuit (ν : ℝ) (u : E) :
    LocallyLipschitzOn {w : E | w ≠ 0} (fun w ↦ ν • u - unitVec w) := fun w hw ↦ by
  obtain ⟨K, s, hs, hlip⟩ := locallyLipschitzOn_unitVec hw
  refine ⟨K, s, hs, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  simpa only [dist_eq_norm, sub_sub_sub_cancel_left, norm_neg, norm_sub_rev] using
    hlip.dist_le_mul a ha b hb

/-- **Pure-pursuit first integral**: along any differentiable relative trajectory `r(t)` avoiding
`0` on `[0, T)` and solving `ṙ = ν u - r̂`, the linear-plus-radial energy
`‖r(t)‖ + ν ⟪r(t), u⟫` decays at constant rate `-(1 - ν²)`. -/
theorem pure_pursuit_first_integral {ν T : ℝ} {u : E} (hu : ‖u‖ = 1)
    {r : ℝ → E} (hcont : ContinuousOn r (Ico 0 T))
    (hsol : ∀ t ∈ Ico 0 T, r t ≠ 0 ∧ HasDerivWithinAt r (ν • u - unitVec (r t)) (Ico 0 T) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ‖r t‖ + ν * ⟪r t, u⟫ = ‖r 0‖ + ν * ⟪r 0, u⟫ - (1 - ν ^ 2) * t := by
  let Φ : ℝ → ℝ := fun s ↦ ‖r s‖ + ν * ⟪r s, u⟫ - (ν ^ 2 - 1) * s
  have hΦ_cont : ContinuousOn Φ (Icc 0 t) := by
    have hr' : ContinuousOn r (Icc 0 t) := hcont.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact ((hr'.norm.add (continuousOn_const.mul (hr'.inner continuousOn_const))).sub
      (continuousOn_const.mul continuousOn_id))
  have hΦ_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt Φ 0 (Ici s) s := fun s hs ↦ by
    have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    obtain ⟨hr_ne, hr_der⟩ := hsol s hsT
    have hr_right : HasDerivWithinAt r (ν • u - unitVec (r s)) (Ici s) s :=
      (hr_der.mono (Ico_subset_Ico_left hs.1)).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hsT.2))
          fun _ hz ↦ ⟨hz.1, hz.2⟩)
    have hnorm : HasDerivWithinAt (fun τ ↦ ‖r τ‖) (ν * ⟪unitVec (r s), u⟫ - 1) (Ici s) s := by
      have hfd := (TauCeti.hasFDerivAt_norm_of_ne hr_ne).comp_hasDerivWithinAt s hr_right
      refine hfd.congr_deriv ?_
      change ‖r s‖⁻¹ * ⟪r s, ν • u - unitVec (r s)⟫ = ν * ⟪unitVec (r s), u⟫ - 1
      rw [← real_inner_smul_left, ← unitVec_def, inner_sub_right, real_inner_smul_right,
        inner_unitVec_self hr_ne]
    have hlin : HasDerivWithinAt (fun τ ↦ ν * ⟪r τ, u⟫)
        (ν ^ 2 - ν * ⟪unitVec (r s), u⟫) (Ici s) s := by
      have hi := (hr_right.inner ℝ (hasDerivWithinAt_const s (Ici s) u)).const_mul ν
      refine hi.congr_deriv ?_
      rw [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      ring
    have hsub_der : HasDerivWithinAt (fun τ ↦ (ν ^ 2 - 1) * τ) (ν ^ 2 - 1) (Ici s) s := by
      simpa using (hasDerivWithinAt_id s (Ici s)).const_mul (ν ^ 2 - 1)
    exact ((hnorm.add hlin).sub hsub_der).congr_deriv (by ring)
  have hconst := constant_of_has_deriv_right_zero hΦ_cont hΦ_deriv t ⟨ht.1, le_rfl⟩
  dsimp only [Φ] at hconst; linarith

/-- **Uniqueness of pure-pursuit capture time**: any pure-pursuit solution starting at `xP₀`
against `constHeadingEvader xE₀ ν u` (with `ν ∈ [0, 1)`, `‖u‖ = 1`) must capture at exact time
`(‖xE₀ - xP₀‖ + ν ⟪xE₀ - xP₀, u⟫) / (1 - ν²)`. -/
theorem pure_pursuit_capture_time_eq {ν T : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {xP₀ xE₀ u : E}
    (hu : ‖u‖ = 1) {xP : ℝ → E}
    (hxP : IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u) T xP) :
    T = purePursuitCaptureTimeOfInner ν (xE₀ - xP₀) u := by
  let xE := constHeadingEvader xE₀ ν u
  let r : ℝ → E := fun t ↦ xE t - xP t
  let Φ : ℝ → ℝ := fun s ↦ ‖r s‖ + ν * ⟪r s, u⟫ - (ν ^ 2 - 1) * s
  have hr_cont : ContinuousOn r (Icc 0 T) :=
    ((isSimpleMotionCurve_constHeadingEvader xE₀ hν₀ hu.le).continuousOn.mono
      Icc_subset_Ici_self).sub (hxP.isSimpleMotionCurve.continuousOn.mono Icc_subset_Ici_self)
  have hr_sol : ∀ t ∈ Ico 0 T,
      r t ≠ 0 ∧ HasDerivWithinAt r (ν • u - unitVec (r t)) (Ico 0 T) t := fun t ht ↦
    ⟨sub_ne_zero.mpr (hxP.ne_of_mem_Ico ht).symm,
      (hasDerivWithinAt_constHeadingEvader xE₀ ν u (Ico 0 T) t).sub (hxP.hasDerivWithinAt ht)⟩
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) :=
    ((hr_cont.norm.add (continuousOn_const.mul (hr_cont.inner continuousOn_const))).sub
      (continuousOn_const.mul continuousOn_id))
  have hΦ_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt Φ 0 (Ici t) t := fun t ht ↦ by
    have heq : ∀ s ∈ Ico t T, Φ s = Φ t := fun s hs ↦ by
      have h1 := pure_pursuit_first_integral hu (hr_cont.mono Ico_subset_Icc_self)
        hr_sol ⟨ht.1.trans hs.1, hs.2⟩
      have h2 := pure_pursuit_first_integral hu (hr_cont.mono Ico_subset_Icc_self)
        hr_sol ht
      dsimp only [Φ]; linarith
    have hnhds : Ico t T ∈ 𝓝[Ici t] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) fun _ hz ↦ ⟨hz.1, hz.2⟩
    exact (hasDerivWithinAt_const t (Ici t) (Φ t)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhds fun _ hs ↦ heq _ hs) rfl
  have hT_eq := constant_of_has_deriv_right_zero hΦ_cont hΦ_deriv T ⟨hxP.pos.le, le_rfl⟩
  have hrT : r T = 0 := sub_eq_zero.mpr hxP.capture_eq.symm
  have hr0 : r 0 = xE₀ - xP₀ := by simp [r, xE, hxP.apply_zero]
  dsimp only [Φ] at hT_eq
  rw [hrT, norm_zero, inner_zero_left, mul_zero, add_zero, hr0, mul_zero, sub_zero] at hT_eq
  have hden : 1 - ν ^ 2 ≠ 0 := one_sub_sq_ne_zero hν₀ hν₁
  rw [purePursuitCaptureTimeOfInner_def]; field_simp [hden]; linarith

/-- **Trajectory uniqueness on `[0, T]`**: any two pure-pursuit solutions starting at `xP₀` against
`constHeadingEvader xE₀ ν u` coincide on `[0, T]`. -/
theorem pure_pursuit_eqOn_Icc {ν T₁ T₂ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) {xP₀ xE₀ u : E}
    (hu : ‖u‖ = 1) {xP₁ xP₂ : ℝ → E}
    (hxP₁ : IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u) T₁ xP₁)
    (hxP₂ : IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u) T₂ xP₂) :
    T₁ = T₂ ∧ EqOn xP₁ xP₂ (Icc 0 T₁) := by
  have hTeq : T₁ = T₂ :=
    (pure_pursuit_capture_time_eq hν₀ hν₁ hu hxP₁).trans
      (pure_pursuit_capture_time_eq hν₀ hν₁ hu hxP₂).symm
  subst hTeq
  refine ⟨rfl, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · rw [hxP₁.capture_eq, hxP₂.capture_eq]
  · let Ω : Set E := {w : E | w ≠ 0}
    let vRel : E → E := fun w ↦ ν • u - unitVec w
    have mkSol : ∀ yP, IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u) T₁ yP →
        ODE.IsLocalForwardODESol vRel Ω (xE₀ - xP₀) t
          (fun s ↦ constHeadingEvader xE₀ ν u s - yP s) := fun yP hyP ↦
      ⟨ht.1, by simp [hyP.apply_zero],
        fun s hs ↦ sub_ne_zero.mpr (hyP.ne_of_mem_Ico ⟨hs.1, hs.2.trans_lt ht_lt⟩).symm,
        fun s hs ↦ ((hasDerivWithinAt_constHeadingEvader xE₀ ν u (Ico 0 T₁) s).sub
          (hyP.hasDerivWithinAt ⟨hs.1, hs.2.trans_lt ht_lt⟩)).mono
            fun _ hz ↦ ⟨hz.1, hz.2.trans_lt ht_lt⟩⟩
    have heq := ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_relPursuit ν u)
      (mkSol xP₁ hxP₁) (mkSol xP₂ hxP₂) ⟨ht.1, le_rfl⟩
    exact sub_right_inj.mp heq

/-- **Existence of the pure-pursuit trajectory and exact capture time**: in any real Hilbert
space `E`, for `ν ∈ [0, 1)`, `xE₀ ≠ xP₀`, and unit heading `u`, there exists a pure-pursuit
solution `xP` against `constHeadingEvader xE₀ ν u` capturing at exact finite time
`tCapture = (‖xE₀ - xP₀‖ + ν ⟪xE₀ - xP₀, u⟫) / (1 - ν²)`. -/
theorem exists_isPurePursuitSol [CompleteSpace E] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xP₀ xE₀ u : E} (hne : xE₀ ≠ xP₀) (hu : ‖u‖ = 1) :
    ∃ xP : ℝ → E, IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u)
      (purePursuitCaptureTimeOfInner ν (xE₀ - xP₀) u) xP := by
  let Ω : Set E := {w : E | w ≠ 0}
  let vRel : E → E := fun w ↦ ν • u - unitVec w
  have hr₀_mem : xE₀ - xP₀ ∈ Ω := sub_ne_zero.mpr hne
  let Tf : ℝ := purePursuitCaptureTimeOfInner ν (xE₀ - xP₀) u
  have hTf_pos : 0 < Tf := purePursuitCaptureTimeOfInner_pos hν₀ hν₁ hr₀_mem hu
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_ne
      (locallyLipschitzOn_relPursuit ν u) hr₀_mem with
    ⟨r, hr_glob, _⟩ | ⟨Tmax, hTmax_pos, r, _, hr_sol, _, hexit⟩
  · exfalso
    have hfi := pure_pursuit_first_integral hu
      (hr_glob.continuousOn.mono Ico_subset_Ici_self)
      (fun t ht ↦ ⟨hr_glob.mem_domain ht.1,
        (hr_glob.hasDerivWithinAt ht.1).mono Ico_subset_Ici_self⟩)
      (⟨by linarith, by linarith⟩ : Tf + 1 ∈ Ico 0 (Tf + 2))
    rw [hr_glob.apply_zero] at hfi
    have hlow := one_sub_mul_norm_le_inner_add hν₀ hu (r (Tf + 1))
    have hnonneg : 0 ≤ (1 - ν) * ‖r (Tf + 1)‖ := mul_nonneg (sub_nonneg.mpr hν₁.le) (norm_nonneg _)
    have hE₀ : (1 - ν ^ 2) * Tf = ‖xE₀ - xP₀‖ + ν * ⟪xE₀ - xP₀, u⟫ := by
      have hden : 1 - ν ^ 2 ≠ 0 := one_sub_sq_ne_zero hν₀ hν₁
      dsimp only [Tf, purePursuitCaptureTimeOfInner]; field_simp [hden]
    have hpos_sq : 0 < 1 - ν ^ 2 := one_sub_sq_pos hν₀ hν₁
    linarith
  · have hr_lip : LipschitzOnWith (Real.toNNReal (ν + 1)) r (Ico 0 Tmax) := by
      refine (convex_Ico 0 Tmax).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht ↦ hr_sol.hasDerivWithinAt ht) fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by linarith)]
      calc
        ‖vRel (r t)‖ ≤ ‖ν • u‖ + ‖unitVec (r t)‖ := norm_sub_le _ _
        _ ≤ ν * 1 + 1 := by
          rw [norm_smul, Real.norm_of_nonneg hν₀, hu]
          exact add_le_add le_rfl (norm_unitVec_le_one _)
        _ = ν + 1 := by ring
    obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp
      ((cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hr_lip.uniformContinuousOn
        (le_principal_iff.mpr (Ico_mem_nhdsLT hTmax_pos)))
    let rExt : ℝ → E := fun t ↦ if t < Tmax then r t else L
    have hrExt_eq_Ico : EqOn rExt r (Ico 0 Tmax) := fun _ hs ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
    have hrExt_cont : ContinuousOn rExt (Icc 0 Tmax) := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
      · have hlt_tend : Tendsto rExt (𝓝[Ico 0 Tmax] Tmax) (𝓝 L) := by
          refine hL.congr' ?_ |>.mono_left (nhdsWithin_mono Tmax fun _ h ↦ h.2)
          filter_upwards [Ico_mem_nhdsLT hTmax_pos] with s hs
          exact (hrExt_eq_Ico hs).symm
        rw [ht_eq, ContinuousWithinAt, show rExt Tmax = L by simp [rExt],
          show 𝓝[Icc 0 Tmax] Tmax = 𝓝[insert Tmax (Ico 0 Tmax)] Tmax by
            rw [insert_right_Ico (ht_eq ▸ ht.1)], nhdsWithin_insert, tendsto_sup]
        exact ⟨by simpa [rExt] using tendsto_pure_nhds rExt Tmax, hlt_tend⟩
      · have hnhds : Ico 0 Tmax ∈ 𝓝[Icc 0 Tmax] t :=
          mem_of_superset (inter_mem_nhdsWithin (Icc 0 Tmax) (Iio_mem_nhds ht_lt))
            fun _ hz ↦ ⟨hz.1.1, hz.2⟩
        exact ((hr_sol.continuousOn t ⟨ht.1, ht_lt⟩).congr hrExt_eq_Ico
          (hrExt_eq_Ico ⟨ht.1, ht_lt⟩)).mono_of_mem_nhdsWithin hnhds
    have hL_zero : L = 0 := by
      by_contra hL_ne
      let K : Set E := rExt '' Icc 0 Tmax
      have hK_sub : K ⊆ Ω := by
        rintro _ ⟨t, ht, rfl⟩
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · simpa [rExt, ht_eq] using show L ∈ Ω from hL_ne
        · simpa [rExt, ht_lt] using show r t ∈ Ω from hr_sol.mem_domain ⟨ht.1, ht_lt⟩
      obtain ⟨t₀, ht₀, hout⟩ := hexit K (isCompact_Icc.image_of_continuousOn hrExt_cont) hK_sub
      exact hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨t₀, Ico_subset_Icc_self ht₀, hrExt_eq_Ico ht₀⟩
    have hTmax_eq : Tmax = Tf := by
      have hfi_ev : ∀ᶠ t in 𝓝[<] Tmax,
          ‖r t‖ + ν * ⟪r t, u⟫ = ‖xE₀ - xP₀‖ + ν * ⟪xE₀ - xP₀, u⟫ - (1 - ν ^ 2) * t := by
        filter_upwards [Ico_mem_nhdsLT hTmax_pos] with t ht
        have hfi := pure_pursuit_first_integral hu hr_sol.continuousOn
          (fun s hs ↦ ⟨hr_sol.mem_domain hs, hr_sol.hasDerivWithinAt hs⟩) ht
        rwa [hr_sol.apply_zero] at hfi
      have hlim_lhs : Tendsto (fun t ↦ ‖r t‖ + ν * ⟪r t, u⟫) (𝓝[<] Tmax) (𝓝 0) := by
        rw [hL_zero] at hL
        simpa using (hL.norm.add (tendsto_const_nhds.mul (hL.inner tendsto_const_nhds)))
      have hlim_rhs : Tendsto (fun t ↦ ‖xE₀ - xP₀‖ + ν * ⟪xE₀ - xP₀, u⟫ - (1 - ν ^ 2) * t)
          (𝓝[<] Tmax) (𝓝 (‖xE₀ - xP₀‖ + ν * ⟪xE₀ - xP₀, u⟫ - (1 - ν ^ 2) * Tmax)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
      have heq0 := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' (hfi_ev.mono fun _ h ↦ h.symm))
      have hden : 1 - ν ^ 2 ≠ 0 := one_sub_sq_ne_zero hν₀ hν₁
      dsimp only [Tf, purePursuitCaptureTimeOfInner]; field_simp [hden]; linarith
    let xE := constHeadingEvader xE₀ ν u
    let xP : ℝ → E := fun t ↦ if t < Tmax then xE t - r t else xE Tmax
    have hxP_eq_Ico : EqOn xP (fun t ↦ xE t - r t) (Ico 0 Tmax) := fun _ ht ↦
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    have hxP_cont_Icc : ContinuousOn xP (Icc 0 Tmax) := by
      have h1 : ContinuousOn (fun t ↦ xE t - rExt t) (Icc 0 Tmax) :=
        ((isSimpleMotionCurve_constHeadingEvader xE₀ hν₀ hu.le).continuousOn.mono
          Icc_subset_Ici_self).sub hrExt_cont
      refine h1.congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
      · simp [xP, rExt, ht_eq, hL_zero]
      · simp [xP, rExt, ht_lt]
    have hxP_deriv_Ico : ∀ t ∈ Ico 0 Tmax,
        xP t ≠ xE t ∧ HasDerivWithinAt xP (unitVec (xE t - xP t)) (Ico 0 Tmax) t := by
      intro t ht
      have hsub_eq : xE t - xP t = r t := by rw [hxP_eq_Ico ht]; module
      refine ⟨fun h ↦ hr_sol.mem_domain ht (by rw [← hsub_eq, h, sub_self]), ?_⟩
      have hd : HasDerivWithinAt (fun s ↦ xE s - r s) (ν • u - vRel (r t)) (Ico 0 Tmax) t :=
        (hasDerivWithinAt_constHeadingEvader xE₀ ν u (Ico 0 Tmax) t).sub
          (hr_sol.hasDerivWithinAt ht)
      rw [show ν • u - vRel (r t) = unitVec (xE t - xP t) by
        dsimp only [vRel]; rw [hsub_eq]; module] at hd
      exact hd.congr hxP_eq_Ico (hxP_eq_Ico ht)
    have hxP_lip_Ico : LipschitzOnWith 1 xP (Ico 0 Tmax) :=
      (convex_Ico 0 Tmax).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t ht ↦ (hxP_deriv_Ico t ht).2) fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact norm_unitVec_le_one _
    have hxP_lip_Icc : LipschitzOnWith 1 xP (Icc 0 Tmax) :=
      lipschitzOnWith_one_Icc_of_Ico hTmax_pos
        ((hxP_cont_Icc Tmax ⟨hTmax_pos.le, le_rfl⟩).mono Ico_subset_Icc_self) hxP_lip_Ico
    have hxP_smc : IsSimpleMotionCurve xP₀ 0 1 xP :=
      isSimpleMotionCurve_const_tail hTmax_pos (by simp [xP, hTmax_pos, xE, hr_sol.apply_zero])
        hxP_lip_Icc fun τ hτ ↦ ite_eq_right_iff.mpr fun hlt ↦ absurd hτ hlt.not_ge
    have hgoal : IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u) Tmax xP :=
      ⟨hTmax_pos, hxP_smc, hxP_deriv_Ico, by simp [xP, xE]⟩
    exact ⟨xP, (show Tmax = purePursuitCaptureTimeOfInner ν (xE₀ - xP₀) u from hTmax_eq) ▸ hgoal⟩

/-- **Existence, uniqueness, and exact capture time of pure pursuit**: against
`constHeadingEvader xE₀ ν u` (`ν ∈ [0, 1)`, `‖u‖ = 1`, `xE₀ ≠ xP₀`), there exists a pure-pursuit
solution capturing at `purePursuitCaptureTimeOfInner ν (xE₀ - xP₀) u`, and every pure-pursuit
solution captures at the same time and coincides with it on `[0, tCapture]`. -/
theorem pure_pursuit_capture_time [CompleteSpace E] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xP₀ xE₀ u : E} (hne : xE₀ ≠ xP₀) (hu : ‖u‖ = 1) :
    ∃ xP : ℝ → E,
      IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u)
        (purePursuitCaptureTimeOfInner ν (xE₀ - xP₀) u) xP ∧
      ∀ T yP, IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u) T yP →
        T = purePursuitCaptureTimeOfInner ν (xE₀ - xP₀) u ∧
        EqOn yP xP (Icc 0 (purePursuitCaptureTimeOfInner ν (xE₀ - xP₀) u)) := by
  obtain ⟨xP, hxP⟩ := exists_isPurePursuitSol hν₀ hν₁ hne hu
  refine ⟨xP, hxP, fun T yP hyP ↦ ?_⟩
  obtain ⟨hT, heq⟩ := pure_pursuit_eqOn_Icc hν₀ hν₁ hu hyP hxP
  exact ⟨hT, hT ▸ heq⟩

/-- Polar-angle form of `pure_pursuit_capture_time`: when `‖xE₀ - xP₀‖ = d > 0` and
`⟪unitVec (xE₀ - xP₀), u⟫ = cos θ`, pure-pursuit capture occurs at exact time
`purePursuitCaptureTime ν d θ` and exact location `xE₀ + (purePursuitCaptureRadius ν d θ) • u`. -/
theorem pure_pursuit_capture_time_angle [CompleteSpace E] {ν d θ : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) (hd : 0 < d) {xP₀ xE₀ u : E} (hdist : ‖xE₀ - xP₀‖ = d) (hu : ‖u‖ = 1)
    (hcos : ⟪unitVec (xE₀ - xP₀), u⟫ = Real.cos θ) :
    ∃ xP : ℝ → E,
      IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u) (purePursuitCaptureTime ν d θ) xP ∧
      xP (purePursuitCaptureTime ν d θ) = xE₀ + (purePursuitCaptureRadius ν d θ) • u ∧
      ∀ T yP, IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u) T yP →
        T = purePursuitCaptureTime ν d θ ∧
        yP T = xE₀ + (purePursuitCaptureRadius ν d θ) • u := by
  have hne : xE₀ ≠ xP₀ := sub_ne_zero.mp (norm_pos_iff.mp (hdist ▸ hd))
  obtain ⟨xP, hxP, huniq⟩ := pure_pursuit_capture_time hν₀ hν₁ hne hu
  rw [purePursuitCaptureTimeOfInner_eq hdist hcos] at hxP huniq
  refine ⟨xP, hxP, by rw [hxP.capture_eq, constHeadingEvader_at_captureTime], fun T yP hyP ↦ ?_⟩
  obtain ⟨rfl, _⟩ := huniq T yP hyP
  exact ⟨rfl, by rw [hyP.capture_eq, constHeadingEvader_at_captureTime]⟩

end InnerCapture

end PurePursuit

/-! ### Section 3: Apollonius Radial Intersection, Leakage Theorem, and Target Witnesses -/

section ApolloniusLeakage

/-- Positive radial distance from `x_{E,0}` to `apCircle ν x_{E,0} x_{P,0}` along a ray at angle
`θ` to `x_{E,0} - x_{P,0}`:
`r_A(θ) = ν d (ν cos θ + √(1 - ν² sin² θ)) / (1 - ν²)`. -/
def apRadiusAlongRay (ν d θ : ℝ) : ℝ :=
  ν * d * (ν * Real.cos θ + Real.sqrt (1 - ν ^ 2 * Real.sin θ ^ 2)) / (1 - ν ^ 2)

/-- Companion negative root of the Apollonius ray quadratic. -/
def apRadiusAlongRayNeg (ν d θ : ℝ) : ℝ :=
  ν * d * (ν * Real.cos θ - Real.sqrt (1 - ν ^ 2 * Real.sin θ ^ 2)) / (1 - ν ^ 2)

/-- Definitional unfolding of `apRadiusAlongRay`. -/
theorem apRadiusAlongRay_def (ν d θ : ℝ) :
    apRadiusAlongRay ν d θ =
      ν * d * (ν * Real.cos θ + Real.sqrt (1 - ν ^ 2 * Real.sin θ ^ 2)) / (1 - ν ^ 2) :=
  rfl

private lemma one_sub_sq_sin_sq_pos {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (θ : ℝ) :
    0 < 1 - ν ^ 2 * Real.sin θ ^ 2 := by
  have hνsq : ν ^ 2 < 1 := by nlinarith
  have hprod : ν ^ 2 * Real.sin θ ^ 2 ≤ ν ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg ν) (Real.sin_sq_le_one θ)
  linarith

private lemma abs_mul_cos_lt_sqrt {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1) (θ : ℝ) :
    |ν * Real.cos θ| < Real.sqrt (1 - ν ^ 2 * Real.sin θ ^ 2) := by
  have hνsq : ν ^ 2 < 1 := by nlinarith
  have hrad := one_sub_sq_sin_sq_pos hν₀ hν₁ θ
  refine (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [sq_abs, Real.sq_sqrt hrad.le, mul_pow, Real.cos_sq' θ]
  nlinarith

/-- Strict positivity of `apRadiusAlongRay` for `ν ∈ (0, 1)` and `d > 0`. -/
theorem apRadiusAlongRay_pos {ν d : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hd : 0 < d) (θ : ℝ) :
    0 < apRadiusAlongRay ν d θ := by
  rw [apRadiusAlongRay_def]
  have h := (abs_lt.mp (abs_mul_cos_lt_sqrt hν₀.le hν₁ θ)).1
  exact div_pos (mul_pos (mul_pos hν₀ hd) (by linarith)) (one_sub_sq_pos hν₀.le hν₁)

/-- Strict negativity of `apRadiusAlongRayNeg` for `ν ∈ (0, 1)` and `d > 0`. -/
theorem apRadiusAlongRayNeg_neg {ν d : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hd : 0 < d) (θ : ℝ) :
    apRadiusAlongRayNeg ν d θ < 0 := by
  rw [apRadiusAlongRayNeg]
  have h := (abs_lt.mp (abs_mul_cos_lt_sqrt hν₀.le hν₁ θ)).2
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hν₀ hd) (by linarith))
    (one_sub_sq_pos hν₀.le hν₁)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact quadratic factorization along a ray from `x_{E,0}`**: for any `s : ℝ`,
`‖(xE₀ + s • u) - xE₀‖² - ν² ‖(xE₀ + s • u) - xP₀‖² = (1 - ν²) (s - s₊) (s - s₋)`. -/
theorem ray_apollonius_norm_sq_factor {ν d θ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    {xP₀ xE₀ u : E} (hdist : ‖xE₀ - xP₀‖ = d) (hu : ‖u‖ = 1)
    (hcos : ⟪unitVec (xE₀ - xP₀), u⟫ = Real.cos θ) (s : ℝ) :
    ‖(xE₀ + s • u) - xE₀‖ ^ 2 - ν ^ 2 * ‖(xE₀ + s • u) - xP₀‖ ^ 2 =
      (1 - ν ^ 2) * (s - apRadiusAlongRay ν d θ) * (s - apRadiusAlongRayNeg ν d θ) := by
  have hnorm1 : ‖(xE₀ + s • u) - xE₀‖ ^ 2 = s ^ 2 := by
    rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  have hinner : ⟪xE₀ - xP₀, u⟫ = d * Real.cos θ := by
    conv_lhs => rw [← norm_smul_unitVec (xE₀ - xP₀), real_inner_smul_left, hdist, hcos]
  have hnorm2 : ‖(xE₀ + s • u) - xP₀‖ ^ 2 = d ^ 2 + 2 * d * s * Real.cos θ + s ^ 2 := by
    rw [show (xE₀ + s • u) - xP₀ = (xE₀ - xP₀) + s • u by abel, norm_add_sq_real, hdist,
      real_inner_smul_right, hinner, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [hnorm1, hnorm2]
  have hden : 1 - ν ^ 2 ≠ 0 := one_sub_sq_ne_zero hν₀ hν₁
  let A : ℝ := ν ^ 2 * d * Real.cos θ
  let B : ℝ := ν * d * Real.sqrt (1 - ν ^ 2 * Real.sin θ ^ 2)
  have hs_p : apRadiusAlongRay ν d θ = (A + B) / (1 - ν ^ 2) := by
    rw [apRadiusAlongRay_def]; dsimp only [A, B]; ring
  have hs_m : apRadiusAlongRayNeg ν d θ = (A - B) / (1 - ν ^ 2) := by
    rw [apRadiusAlongRayNeg]; dsimp only [A, B]; ring
  have hB_sq : B ^ 2 = ν ^ 2 * d ^ 2 * (1 - ν ^ 2 * Real.sin θ ^ 2) := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt (one_sub_sq_sin_sq_pos hν₀ hν₁ θ).le]; ring
  have hAB : A ^ 2 - B ^ 2 = -(ν ^ 2 * d ^ 2 * (1 - ν ^ 2)) := by
    rw [hB_sq]; dsimp only [A]; rw [mul_pow, mul_pow, Real.cos_sq' θ]; ring
  rw [hs_p, hs_m]
  calc
    s ^ 2 - ν ^ 2 * (d ^ 2 + 2 * d * s * Real.cos θ + s ^ 2)
        = (1 - ν ^ 2) * s ^ 2 - 2 * A * s + (A ^ 2 - B ^ 2) / (1 - ν ^ 2) := by
          rw [hAB]; dsimp only [A]; field_simp [hden]; ring
    _ = (1 - ν ^ 2) * (s - (A + B) / (1 - ν ^ 2)) * (s - (A - B) / (1 - ν ^ 2)) := by
          field_simp [hden]; ring

/-- Ray characterization of the Apollonius circle boundary: for `s ≥ 0`,
`xE₀ + s • u ∈ apCircle ν xE₀ xP₀ ↔ s = apRadiusAlongRay ν d θ`. -/
theorem ray_mem_apCircle_iff {ν d θ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hd : 0 < d)
    {xP₀ xE₀ u : E} (hdist : ‖xE₀ - xP₀‖ = d) (hu : ‖u‖ = 1)
    (hcos : ⟪unitVec (xE₀ - xP₀), u⟫ = Real.cos θ) {s : ℝ} (hs : 0 ≤ s) :
    xE₀ + s • u ∈ apCircle ν xE₀ xP₀ ↔ s = apRadiusAlongRay ν d θ := by
  rw [mem_apCircle_iff_norm_eq hν₀.le hν₁,
    ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hν₀.le (norm_nonneg _)), mul_pow, ← sub_eq_zero,
    ray_apollonius_norm_sq_factor hν₀.le hν₁ hdist hu hcos s]
  have hden : 1 - ν ^ 2 ≠ 0 := one_sub_sq_ne_zero hν₀.le hν₁
  have hneg : s - apRadiusAlongRayNeg ν d θ ≠ 0 :=
    ne_of_gt (sub_pos.mpr ((apRadiusAlongRayNeg_neg hν₀ hν₁ hd θ).trans_le hs))
  simp [hden, hneg, sub_eq_zero]

/-- The ray point at radius `apRadiusAlongRay ν d θ` lies on `apCircle ν xE₀ xP₀`. -/
theorem ray_mem_apCircle {ν d θ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hd : 0 < d)
    {xP₀ xE₀ u : E} (hdist : ‖xE₀ - xP₀‖ = d) (hu : ‖u‖ = 1)
    (hcos : ⟪unitVec (xE₀ - xP₀), u⟫ = Real.cos θ) :
    xE₀ + (apRadiusAlongRay ν d θ) • u ∈ apCircle ν xE₀ xP₀ :=
  (ray_mem_apCircle_iff hν₀ hν₁ hd hdist hu hcos
    (apRadiusAlongRay_pos hν₀ hν₁ hd θ).le).mpr rfl

/-- Ray characterization of the closed Apollonius disk: for `s ≥ 0`,
`xE₀ + s • u ∈ apDisk ν xE₀ xP₀ ↔ s ≤ apRadiusAlongRay ν d θ`. -/
theorem ray_mem_apDisk_iff {ν d θ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hd : 0 < d)
    {xP₀ xE₀ u : E} (hdist : ‖xE₀ - xP₀‖ = d) (hu : ‖u‖ = 1)
    (hcos : ⟪unitVec (xE₀ - xP₀), u⟫ = Real.cos θ) {s : ℝ} (hs : 0 ≤ s) :
    xE₀ + s • u ∈ apDisk ν xE₀ xP₀ ↔ s ≤ apRadiusAlongRay ν d θ := by
  rw [mem_apDisk_iff_norm_le hν₀.le hν₁,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hν₀.le (norm_nonneg _)), mul_pow, ← sub_nonpos,
    ray_apollonius_norm_sq_factor hν₀.le hν₁ hdist hu hcos s, mul_nonpos_iff]
  have hden : 0 < 1 - ν ^ 2 := one_sub_sq_pos hν₀.le hν₁
  have hpos_neg : 0 < s - apRadiusAlongRayNeg ν d θ :=
    sub_pos.mpr ((apRadiusAlongRayNeg_neg hν₀ hν₁ hd θ).trans_le hs)
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact absurd hpos_neg (not_lt.mpr h2)
    · have : s - apRadiusAlongRay ν d θ ≤ 0 := by nlinarith
      exact sub_nonpos.mp this
  · intro hle
    exact Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos hden.le (sub_nonpos.mpr hle), hpos_neg.le⟩

/-- Any ray point beyond `apRadiusAlongRay ν d θ` lies strictly outside `apDisk ν xE₀ xP₀`. -/
theorem ray_not_mem_apDisk_of_gt {ν d θ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hd : 0 < d)
    {xP₀ xE₀ u : E} (hdist : ‖xE₀ - xP₀‖ = d) (hu : ‖u‖ = 1)
    (hcos : ⟪unitVec (xE₀ - xP₀), u⟫ = Real.cos θ) {s : ℝ}
    (hs : apRadiusAlongRay ν d θ < s) :
    xE₀ + s • u ∉ apDisk ν xE₀ xP₀ := by
  rw [ray_mem_apDisk_iff hν₀ hν₁ hd hdist hu hcos
    ((apRadiusAlongRay_pos hν₀ hν₁ hd θ).le.trans hs.le)]
  exact not_le_of_gt hs

/-- **Strict Apollonius leakage inequality**: for `ν ∈ (0, 1)`, `d > 0`, and `sin θ ≠ 0`,
the pure-pursuit capture radius strictly exceeds the initial Apollonius radius along that ray
(`r_A(θ) < r_E(θ)`). -/
theorem apRadiusAlongRay_lt_purePursuitCaptureRadius {ν d θ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hd : 0 < d) (hsin : Real.sin θ ≠ 0) :
    apRadiusAlongRay ν d θ < purePursuitCaptureRadius ν d θ := by
  rw [apRadiusAlongRay_def, purePursuitCaptureRadius_def]
  have hrad_pos : 0 < 1 - ν ^ 2 * Real.sin θ ^ 2 := one_sub_sq_sin_sq_pos hν₀.le hν₁ θ
  have hlt1 : Real.sqrt (1 - ν ^ 2 * Real.sin θ ^ 2) < 1 := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp ?_
    rw [Real.sq_sqrt hrad_pos.le, one_pow]
    have hsq_pos : 0 < ν ^ 2 * Real.sin θ ^ 2 :=
      mul_pos (sq_pos_of_pos hν₀) (sq_pos_of_ne_zero hsin)
    linarith
  have hnum : ν * d * (ν * Real.cos θ + Real.sqrt (1 - ν ^ 2 * Real.sin θ ^ 2)) <
      ν * d * (1 + ν * Real.cos θ) := by
    have hcoeff : 0 < ν * d := mul_pos hν₀ hd
    nlinarith
  exact div_lt_div_of_pos_right hnum (one_sub_sq_pos hν₀.le hν₁)

/-- Strict Apollonius leakage inequality for `θ ∈ Ioo 0 Real.pi`. -/
theorem apRadiusAlongRay_lt_purePursuitCaptureRadius_of_Ioo {ν d θ : ℝ} (hν₀ : 0 < ν)
    (hν₁ : ν < 1) (hd : 0 < d) (hθ : θ ∈ Ioo 0 Real.pi) :
    apRadiusAlongRay ν d θ < purePursuitCaptureRadius ν d θ :=
  apRadiusAlongRay_lt_purePursuitCaptureRadius hν₀ hν₁ hd
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'

/-- **Apollonius Leakage Theorem**: for `ν ∈ (0, 1)`, `d > 0`, and `θ ∈ (0, π)`, the exact
pure-pursuit capture point `x_E(t_f(θ))` lies strictly outside `apDisk ν x_{E,0} x_{P,0}`. -/
theorem pure_pursuit_capture_not_mem_apDisk {ν d θ tCapture : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hd : 0 < d) (hθ : θ ∈ Ioo 0 Real.pi) {xP₀ xE₀ u : E} (hdist : ‖xE₀ - xP₀‖ = d)
    (hu : ‖u‖ = 1) (hcos : ⟪unitVec (xE₀ - xP₀), u⟫ = Real.cos θ) {xP : ℝ → E}
    (hxP : IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u) tCapture xP) :
    constHeadingEvader xE₀ ν u tCapture ∉ apDisk ν xE₀ xP₀ := by
  have hTeq : tCapture = purePursuitCaptureTime ν d θ :=
    (pure_pursuit_capture_time_eq hν₀.le hν₁ hu hxP).trans
      (purePursuitCaptureTimeOfInner_eq hdist hcos)
  rw [hTeq, constHeadingEvader_at_captureTime]
  exact ray_not_mem_apDisk_of_gt hν₀ hν₁ hd hdist hu hcos
    (apRadiusAlongRay_lt_purePursuitCaptureRadius_of_Ioo hν₀ hν₁ hd hθ)

/-- A hyperplane orthogonal to `x_T - apCenter ν x_{E,0} x_{P,0}` through any point
`x_T ∉ apDisk ν x_{E,0} x_{P,0}` is disjoint from `apDisk ν x_{E,0} x_{P,0}`. -/
theorem hyperplane_disjoint_apDisk_of_not_mem {ν : ℝ} {xE₀ xP₀ xT : E}
    (hnot : xT ∉ apDisk ν xE₀ xP₀) :
    Disjoint (apDisk ν xE₀ xP₀) {p : E | ⟪p - xT, xT - apCenter ν xE₀ xP₀⟫ = 0} := by
  rw [Set.disjoint_left]
  intro p hp hplane
  rw [mem_apDisk_iff] at hp hnot
  push Not at hnot
  change ⟪p - xT, xT - apCenter ν xE₀ xP₀⟫ = 0 at hplane
  have hsq : ‖p - apCenter ν xE₀ xP₀‖ ^ 2 =
      ‖p - xT‖ ^ 2 + ‖xT - apCenter ν xE₀ xP₀‖ ^ 2 := by
    rw [show p - apCenter ν xE₀ xP₀ = (p - xT) + (xT - apCenter ν xE₀ xP₀) by abel,
      norm_add_sq_real, hplane, mul_zero, add_zero]
  have hlt := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hp.trans_lt hnot)
  linarith [sq_nonneg ‖p - xT‖]

/-- **General Target Leakage Witness**: for `ν ∈ (0, 1)`, `d > 0`, and any `s ∈ (r_A(θ), r_E(θ))`,
the hyperplane target `T` through `x_T = x_{E,0} + s • u` orthogonal to
`x_T - apCenter ν x_{E,0} x_{P,0}` (and `{x_T}`) is disjoint from `apDisk`, yet the evader
reaches `x_T ∈ T` at time `tHit = s / ν > 0` strictly before pure-pursuit capture. -/
theorem target_leakage_witness {ν d θ s : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hd : 0 < d)
    {xP₀ xE₀ u : E} (hdist : ‖xE₀ - xP₀‖ = d) (hu : ‖u‖ = 1)
    (hcos : ⟪unitVec (xE₀ - xP₀), u⟫ = Real.cos θ)
    (hs : s ∈ Ioo (apRadiusAlongRay ν d θ) (purePursuitCaptureRadius ν d θ)) :
    let xT : E := xE₀ + s • u
    let T : Set E := {p : E | ⟪p - xT, xT - apCenter ν xE₀ xP₀⟫ = 0}
    let tHit : ℝ := s / ν
    xT ∈ T ∧
    Disjoint (apDisk ν xE₀ xP₀) T ∧
    Disjoint (apDisk ν xE₀ xP₀) {xT} ∧
    0 < tHit ∧
    tHit < purePursuitCaptureTime ν d θ ∧
    constHeadingEvader xE₀ ν u tHit = xT ∧
    ∀ tCapture xP, IsPurePursuitSol xP₀ (constHeadingEvader xE₀ ν u) tCapture xP →
      tHit < tCapture ∧ xP tHit ≠ constHeadingEvader xE₀ ν u tHit := by
  intro xT T tHit
  have hs_pos : 0 < s := (apRadiusAlongRay_pos hν₀ hν₁ hd θ).trans hs.1
  have hdisj := hyperplane_disjoint_apDisk_of_not_mem
    (ray_not_mem_apDisk_of_gt hν₀ hν₁ hd hdist hu hcos hs.1)
  have hmem : xT ∈ T := by simp [T]
  have ht_lt : tHit < purePursuitCaptureTime ν d θ := by
    have hr := hs.2
    rw [purePursuitCaptureRadius_eq_mul_captureTime] at hr
    exact (div_lt_iff₀' hν₀).mpr hr
  refine ⟨hmem, hdisj, hdisj.mono_right (Set.singleton_subset_iff.mpr hmem),
    div_pos hs_pos hν₀, ht_lt,
    by rw [constHeadingEvader_def, mul_div_cancel₀ _ hν₀.ne'], fun tCapture xP hxP ↦ ?_⟩
  have hTeq : tCapture = purePursuitCaptureTime ν d θ :=
    (pure_pursuit_capture_time_eq hν₀.le hν₁ hu hxP).trans
      (purePursuitCaptureTimeOfInner_eq hdist hcos)
  exact ⟨hTeq ▸ ht_lt, hxP.ne_of_mem_Ico ⟨(div_pos hs_pos hν₀).le, hTeq ▸ ht_lt⟩⟩

/-- Canonical planar initial pursuer position `x_{P,0} = (-d, 0)`. -/
def ex1PursuerInit (d : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 (-d) 0

/-- Canonical planar initial evader position `x_{E,0} = (0, 0)`. -/
def ex1EvaderInit : EuclideanSpace ℝ (Fin 2) := vec2 0 0

/-- In the canonical planar frame (`x_{P,0} = (-d, 0)`, `x_{E,0} = (0, 0)`, `d > 0`), the
offset norm is `d` and `headingVec` gives `(cos θ, sin θ)`. -/
theorem ex1_frame_data {d : ℝ} (hd : 0 < d) (θ : ℝ) :
    ‖ex1EvaderInit - ex1PursuerInit d‖ = d ∧
    unitVec (ex1EvaderInit - ex1PursuerInit d) = vec2 1 0 ∧
    headingVec (unitVec (ex1EvaderInit - ex1PursuerInit d)) θ =
      vec2 (Real.cos θ) (Real.sin θ) := by
  have hdiff : ex1EvaderInit - ex1PursuerInit d = vec2 d 0 := by
    rw [ex1EvaderInit, ex1PursuerInit, vec2_sub, zero_sub, neg_neg, sub_zero]
  have hnorm : ‖ex1EvaderInit - ex1PursuerInit d‖ = d := by
    rw [hdiff, norm_vec2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hd.le]
  have hunit : unitVec (ex1EvaderInit - ex1PursuerInit d) = vec2 1 0 := by
    rw [hdiff, unitVec_vec2_pos_zero hd]
  exact ⟨hnorm, hunit, by rw [hunit, headingVec_vec2_one_zero]⟩

/-- **Planar midpoint target leakage witness**: for all `ν ∈ (0, 1)`, `d > 0`, and `θ ∈ (0, π)`
in the canonical planar frame, placing the target at `s = (r_A(θ) + r_E(θ)) / 2` along
`u = (cos θ, sin θ)` yields a linear target disjoint from `apDisk` reached before capture. -/
theorem target_leakage_midpoint_witness {ν d θ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) (hd : 0 < d)
    (hθ : θ ∈ Ioo 0 Real.pi) :
    let u : EuclideanSpace ℝ (Fin 2) := vec2 (Real.cos θ) (Real.sin θ)
    let s : ℝ := (apRadiusAlongRay ν d θ + purePursuitCaptureRadius ν d θ) / 2
    let xT : EuclideanSpace ℝ (Fin 2) := ex1EvaderInit + s • u
    let T : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | ⟪p - xT, xT - apCenter ν ex1EvaderInit (ex1PursuerInit d)⟫ = 0}
    let tHit : ℝ := s / ν
    xT ∈ T ∧
    Disjoint (apDisk ν ex1EvaderInit (ex1PursuerInit d)) T ∧
    0 < tHit ∧
    tHit < purePursuitCaptureTime ν d θ ∧
    constHeadingEvader ex1EvaderInit ν u tHit = xT ∧
    ∃ xP : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPurePursuitSol (ex1PursuerInit d) (constHeadingEvader ex1EvaderInit ν u)
        (purePursuitCaptureTime ν d θ) xP ∧
      xP (purePursuitCaptureTime ν d θ) ∉ apDisk ν ex1EvaderInit (ex1PursuerInit d) ∧
      xP tHit ≠ constHeadingEvader ex1EvaderInit ν u tHit := by
  intro u s xT T tHit
  obtain ⟨hdist, hunit, hhead⟩ := ex1_frame_data hd θ
  have hu_eq : headingVec (unitVec (ex1EvaderInit - ex1PursuerInit d)) θ = u := hhead
  have hunit_norm : ‖unitVec (ex1EvaderInit - ex1PursuerInit d)‖ = 1 := by
    rw [hunit, norm_vec2]; norm_num
  have hu_norm : ‖u‖ = 1 := by rw [← hu_eq]; exact norm_headingVec hunit_norm θ
  have hcos : ⟪unitVec (ex1EvaderInit - ex1PursuerInit d), u⟫ = Real.cos θ := by
    rw [← hu_eq]; exact inner_headingVec hunit_norm θ
  have hlt := apRadiusAlongRay_lt_purePursuitCaptureRadius_of_Ioo hν₀ hν₁ hd hθ
  have hs : s ∈ Ioo (apRadiusAlongRay ν d θ) (purePursuitCaptureRadius ν d θ) := by
    dsimp only [s]; constructor <;> linarith
  obtain ⟨hmem, hdisj, _, ht_pos, ht_lt, hhit, hne_sol⟩ :=
    target_leakage_witness hν₀ hν₁ hd hdist hu_norm hcos hs
  obtain ⟨xP, hxP, _, _⟩ := pure_pursuit_capture_time_angle hν₀.le hν₁ hd hdist hu_norm hcos
  have hnot_cap : xP (purePursuitCaptureTime ν d θ) ∉
      apDisk ν ex1EvaderInit (ex1PursuerInit d) := by
    rw [hxP.capture_eq]
    exact pure_pursuit_capture_not_mem_apDisk hν₀ hν₁ hd hθ hdist hu_norm hcos hxP
  exact ⟨hmem, hdisj, ht_pos, ht_lt, hhit, xP, hxP, hnot_cap, (hne_sol _ xP hxP).2⟩

/-- **Numerical benchmark witness**: at `ν = 7 / 10`, `d = 1`, `θ = 4 π / 9` (`80°`), and target
placement `s = (17 / 20) r_E(θ)` (`0.85 r_E`), we verify `r_A(θ) < 0.85 r_E(θ) < r_E(θ)`,
disjointness of the resulting target from `apDisk`, and arrival before pure-pursuit capture. -/
theorem ex1_figure_benchmark :
    let ν : ℝ := 7 / 10
    let d : ℝ := 1
    let θ : ℝ := 4 * Real.pi / 9
    let u : EuclideanSpace ℝ (Fin 2) := vec2 (Real.cos θ) (Real.sin θ)
    let s : ℝ := (17 / 20 : ℝ) * purePursuitCaptureRadius ν d θ
    let xT : EuclideanSpace ℝ (Fin 2) := ex1EvaderInit + s • u
    let T : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | ⟪p - xT, xT - apCenter ν ex1EvaderInit (ex1PursuerInit d)⟫ = 0}
    apRadiusAlongRay ν d θ < s ∧
    s < purePursuitCaptureRadius ν d θ ∧
    Disjoint (apDisk ν ex1EvaderInit (ex1PursuerInit d)) T ∧
    constHeadingEvader ex1EvaderInit ν u (s / ν) = xT ∧
    s / ν < purePursuitCaptureTime ν d θ := by
  intro ν d θ u s xT T
  have hν₀ : (0 : ℝ) < ν := by norm_num [ν]
  have hν₁ : ν < 1 := by norm_num [ν]
  have hd : (0 : ℝ) < d := by norm_num [d]
  let φ : ℝ := Real.pi / 18
  have hθ_eq : θ = Real.pi / 2 - φ := by dsimp only [θ, φ]; ring
  have hφ_low : (174 / 1000 : ℝ) < φ := by dsimp only [φ]; linarith [Real.pi_gt_d4]
  have hφ_high : φ < (175 / 1000 : ℝ) := by dsimp only [φ]; linarith [Real.pi_lt_d4]
  have hφ_pos : 0 < φ := by linarith
  have hsin_lt : Real.sin φ < 175 / 1000 := (Real.sin_lt hφ_pos).trans hφ_high
  have hsin_gt : (173 / 1000 : ℝ) < Real.sin φ := by
    have h1 := Real.sin_gt_sub_cube hφ_pos
    have hcube : φ ^ 3 < (175 / 1000 : ℝ) ^ 3 := pow_lt_pow_left₀ hφ_high hφ_pos.le (by norm_num)
    linarith
  have hcos_eq : Real.cos θ = Real.sin φ := by rw [hθ_eq, Real.cos_pi_div_two_sub]
  have hsin_eq : Real.sin θ = Real.cos φ := by rw [hθ_eq, Real.sin_pi_div_two_sub]
  have hcos_low : (173 / 1000 : ℝ) < Real.cos θ := hcos_eq ▸ hsin_gt
  have hcos_high : Real.cos θ < 175 / 1000 := hcos_eq ▸ hsin_lt
  have hsin_sq : (969 / 1000 : ℝ) < Real.sin θ ^ 2 := by
    rw [hsin_eq, Real.cos_sq']
    have hsq_lt : Real.sin φ ^ 2 < (175 / 1000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hsin_lt (by linarith) (by norm_num)
    linarith
  have hrad_lt : Real.sqrt (1 - ν ^ 2 * Real.sin θ ^ 2) < 725 / 1000 := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (by have := Real.sin_sq_le_one θ; dsimp only [ν]; nlinarith)]
    dsimp only [ν]; nlinarith
  have hs_low : apRadiusAlongRay ν d θ < s := by
    rw [apRadiusAlongRay_def, show s = (17 / 20 : ℝ) * purePursuitCaptureRadius ν d θ by rfl,
      purePursuitCaptureRadius_def, mul_div_assoc']
    refine div_lt_div_of_pos_right ?_ (one_sub_sq_pos hν₀.le hν₁)
    dsimp only [ν, d]; nlinarith
  have hs_high : s < purePursuitCaptureRadius ν d θ := by
    have hr_pos := purePursuitCaptureRadius_pos hν₀ hν₁ hd θ
    dsimp only [s]; linarith
  obtain ⟨hdist, hunit, hhead⟩ := ex1_frame_data hd θ
  have hu_eq : headingVec (unitVec (ex1EvaderInit - ex1PursuerInit d)) θ = u := hhead
  have hunit_norm : ‖unitVec (ex1EvaderInit - ex1PursuerInit d)‖ = 1 := by
    rw [hunit, norm_vec2]; norm_num
  have hu_norm : ‖u‖ = 1 := by rw [← hu_eq]; exact norm_headingVec hunit_norm θ
  have hcos : ⟪unitVec (ex1EvaderInit - ex1PursuerInit d), u⟫ = Real.cos θ := by
    rw [← hu_eq]; exact inner_headingVec hunit_norm θ
  obtain ⟨_, hdisj, _, _, ht_lt, hhit, _⟩ :=
    target_leakage_witness hν₀ hν₁ hd hdist hu_norm hcos ⟨hs_low, hs_high⟩
  exact ⟨hs_low, hs_high, hdisj, hhit, ht_lt⟩

end ApolloniusLeakage

end Papers.arxiv_2111_09205

end
