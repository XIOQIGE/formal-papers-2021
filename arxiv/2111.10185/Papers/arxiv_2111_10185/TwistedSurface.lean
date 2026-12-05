module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Altin, "Loxodromes on Twisted
   Surfaces in Euclidean 3-Space", arXiv:2111.10185, https://arxiv.org/abs/2111.10185. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Twisted Surfaces in Euclidean 3-Space and Their First Fundamental Form

This module formalizes Section 1 and the metric foundations of Section 2 of Mustafa Altin,
*Loxodromes on Twisted Surfaces in Euclidean 3-Space* (`arXiv:2111.10185`):

1. Euclidean inner product, norm, arc-length parameter and unit-speed reparametrization, and
   unoriented angle cosine formula in `ℝ³ = EuclideanSpace ℝ (Fin 3)` (Equations `(1)`–`(4)`).
2. Geometric construction of a twisted surface `twistedSurface f g a b` by rotating a planar
   profile curve `α(y) = (f(y), 0, g(y))` around the line through `(a, 0, 0)` parallel to the
   `y`-axis and then rotating around the `z`-axis via `ParametricSurface.rotationZ`, yielding
   parametrization `(5)` and its `b = 0` reduction to a surface of revolution.
3. Coordinate tangent vectors `T_x`, `T_y`, closed-form coefficients `(6y)` of
   `ParametricSurface.firstFundForm`, the first fundamental form line element `(7)`–`(8)`, and
   the arc-length integral formula `(9)` for curves on a twisted surface.

## Main declarations

- `Papers.arxiv_2111_10185.inner_eq_sum_three`,
  `Papers.arxiv_2111_10185.norm_eq_sqrt_inner_self`,
  `Papers.arxiv_2111_10185.norm_eq_sqrt_sum_sq`: Euclidean inner product `(1)` and norm `(2)`.
- `Papers.arxiv_2111_10185.arcLength`, `arcLength_def`, `arcLength_self`,
  `hasDerivAt_arcLength`, `exists_unitSpeed_reparam`: arc-length `(3)` and unit-speed curve.
- `Papers.arxiv_2111_10185.cos_angle_eq_inner_div_norm`,
  `angle_eq_of_cos_eq`: angle cosine formula `(4)`.
- `Papers.arxiv_2111_10185.rotXZ`, `rotYLine`, `twistedSurface`, `twistedSurface_def`,
  `twistedSurface_eq_rotations`, `twistedSurface_zero_twist`: twisted surface `(5)`.
- `Papers.arxiv_2111_10185.hasFDerivAt_twistedSurface`,
  `paramTangent_twistedSurface_zero`, `paramTangent_twistedSurface_one`: coordinate tangents.
- `Papers.arxiv_2111_10185.twistedG11`, `twistedG12`, `twistedG22`,
  `twistedG11_eq`, `twistedG11_nonneg`, `twistedDiscr_eq`, `twistedDiscr_nonneg`,
  `firstFundForm_twistedSurface_zero_zero`, `firstFundForm_twistedSurface_zero_one`,
  `firstFundForm_twistedSurface_one_zero`, `firstFundForm_twistedSurface_one_one`: first
  fundamental form coefficients `(6y)`.
- `Papers.arxiv_2111_10185.firstFundForm_quadratic`, `twistedSurface_lineElement`,
  `hasDerivAt_curveOnSurface`, `norm_deriv_curveOnSurface_eq`,
  `arcLength_twistedSurface_xParam`, `arcLength_twistedSurface_yParam`: `(7)`–`(9)`.

## Source correspondence

- `LOXODROMES_ON_TWISTED_SURFACES_IN_EUCLIDEAN_3-SPACE.tex`:
  `\label{1}`, `\label{9}` (with motivating spherical loxodrome diagram `\label{fig:y}`).

## Formalization Notes

None in the declarations of this module (see `README.md#formalization-notes` for global notes).
-/

public section

namespace Papers.arxiv_2111_10185

open MeasureTheory ParametricSurface Real Set WithLp
open scoped RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Inner product, norm, arc length, and angles in Euclidean 3-space -/

section EuclideanCurves

/-- Coordinate expansion of the Euclidean inner product in `ℝ³` (Equation `(1)`). -/
theorem inner_eq_sum_three (u v : ℝ³) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  ring

/-- Euclidean norm expressed as the square root of the self inner product (Equation `(2)`). -/
theorem norm_eq_sqrt_inner_self (u : ℝ³) :
    ‖u‖ = √⟪u, u⟫ := by
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u)]

/-- Coordinate expansion of `‖u‖` in `ℝ³` (Equations `(1)`–`(2)`). -/
theorem norm_eq_sqrt_sum_sq (u : ℝ³) :
    ‖u‖ = √(u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
  rw [norm_eq_sqrt_inner_self, inner_eq_sum_three]
  ring_nf

/-- Arc-length function `t(s) = ∫_{s₀}^s ‖α'(u)‖ du` of a space curve `α : ℝ → ℝ³`
(Equation `(3)`). -/
def arcLength (α : ℝ → ℝ³) (s₀ s : ℝ) : ℝ :=
  ∫ u in s₀..s, ‖deriv α u‖

/-- Defining integral formula for `arcLength`. -/
theorem arcLength_def (α : ℝ → ℝ³) (s₀ s : ℝ) :
    arcLength α s₀ s = ∫ u in s₀..s, ‖deriv α u‖ := by
  rw [arcLength]

@[simp]
theorem arcLength_self (α : ℝ → ℝ³) (s₀ : ℝ) : arcLength α s₀ s₀ = 0 := by
  simp [arcLength_def]

/-- Fundamental theorem of calculus for `arcLength` when `u ↦ ‖deriv α u‖` is continuous at `s`,
strongly measurable near `s`, and interval integrable from `s₀` to `s` (Equation `(3)`). -/
theorem hasDerivAt_arcLength {α : ℝ → ℝ³} {s₀ s : ℝ}
    (hcont : ContinuousAt (fun u ↦ ‖deriv α u‖) s)
    (hmeas : StronglyMeasurableAtFilter (fun u ↦ ‖deriv α u‖) (𝓝 s) volume)
    (hint : IntervalIntegrable (fun u ↦ ‖deriv α u‖) volume s₀ s) :
    HasDerivAt (arcLength α s₀) ‖deriv α s‖ s := by
  rw [show arcLength α s₀ = fun u ↦ ∫ x in s₀..u, ‖deriv α x‖ from
    funext (arcLength_def α s₀)]
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- **Unit-speed reparametrization (Equation `(3)`).** On an open interval `(a, b)` containing
`s₀`, if `α` is continuously differentiable and regular (`deriv α u ≠ 0` on `(a, b)`), then
`t(s) = arcLength α s₀ s` maps `(a, b)` strictly monotonically and bijectively onto `J`, and its
inverse `τ` satisfies `‖deriv (α ∘ τ) t‖ = 1` on `J`. -/
theorem exists_unitSpeed_reparam {α : ℝ → ℝ³} {a b s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo a b)
    (hdiff : ∀ u ∈ Ioo a b, DifferentiableAt ℝ α u)
    (hcd : ContinuousOn (deriv α) (Ioo a b))
    (hreg : ∀ u ∈ Ioo a b, deriv α u ≠ 0) :
    let J := arcLength α s₀ '' Ioo a b
    ∃ τ : ℝ → ℝ,
      Set.MapsTo τ J (Ioo a b) ∧
      (∀ s ∈ Ioo a b, τ (arcLength α s₀ s) = s) ∧
      (∀ t ∈ J, arcLength α s₀ (τ t) = t) ∧
      (∀ t ∈ J, ‖deriv (α ∘ τ) t‖ = 1) := by
  intro J
  let tFun := arcLength α s₀
  have hcontN : ContinuousOn (fun u ↦ ‖deriv α u‖) (Ioo a b) := hcd.norm
  have ht_deriv : ∀ u ∈ Ioo a b, HasDerivAt tFun ‖deriv α u‖ u := by
    intro u hu
    have hcont_at : ContinuousAt (fun w ↦ ‖deriv α w‖) u :=
      hcontN.continuousAt (isOpen_Ioo.mem_nhds hu)
    have hmeas : StronglyMeasurableAtFilter (fun w ↦ ‖deriv α w‖) (𝓝 u) volume :=
      hcontN.stronglyMeasurableAtFilter isOpen_Ioo u hu
    have hint : IntervalIntegrable (fun w ↦ ‖deriv α w‖) volume s₀ u :=
      (hcontN.mono (ordConnected_Ioo.uIcc_subset hs₀ hu)).intervalIntegrable
    exact hasDerivAt_arcLength hcont_at hmeas hint
  have ht_mono : StrictMonoOn tFun (Ioo a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b) ?_ fun u hu ↦ ?_
    · exact fun u hu ↦ (ht_deriv u hu).continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hu
      rw [(ht_deriv u hu).deriv]
      exact norm_pos_iff.mpr (hreg u hu)
  have ht_cont : ContinuousOn tFun (Ioo a b) :=
    fun u hu ↦ (ht_deriv u hu).continuousAt.continuousWithinAt
  classical
  let τ : ℝ → ℝ := Function.invFunOn tFun (Ioo a b)
  have hmaps : MapsTo τ J (Ioo a b) := by
    rintro t ⟨s, hs, rfl⟩
    exact Function.invFunOn_mem ⟨s, hs, rfl⟩
  have hleft : ∀ s ∈ Ioo a b, τ (tFun s) = s := by
    intro s hs
    exact ht_mono.injOn (Function.invFunOn_mem ⟨s, hs, rfl⟩) hs
      (Function.invFunOn_eq ⟨s, hs, rfl⟩)
  have hright : ∀ t ∈ J, tFun (τ t) = t := by
    intro t ht
    exact Function.invFunOn_eq ht
  refine ⟨τ, hmaps, hleft, hright, fun t ht ↦ ?_⟩
  have hτ_mem : τ t ∈ Ioo a b := hmaps ht
  have hnorm_pos : 0 < ‖deriv α (τ t)‖ := norm_pos_iff.mpr (hreg (τ t) hτ_mem)
  have hJ_nhds : J ∈ 𝓝 t := by
    let s := τ t
    have hs_mem : s ∈ Ioo a b := hτ_mem
    let u₁ := (a + s) / 2
    let u₂ := (s + b) / 2
    have hu₁_lt : u₁ < s := by dsimp [u₁]; linarith [hs_mem.1]
    have hu₂_gt : s < u₂ := by dsimp [u₂]; linarith [hs_mem.2]
    have hu₁_mem : u₁ ∈ Ioo a b :=
      ⟨by dsimp [u₁]; linarith [hs_mem.1], hu₁_lt.trans hs_mem.2⟩
    have hu₂_mem : u₂ ∈ Ioo a b :=
      ⟨hs_mem.1.trans hu₂_gt, by dsimp [u₂]; linarith [hs_mem.2]⟩
    have hts : tFun s = t := hright t ht
    have ht₁ : tFun u₁ < t := by rw [← hts]; exact ht_mono hu₁_mem hs_mem hu₁_lt
    have ht₂ : t < tFun u₂ := by rw [← hts]; exact ht_mono hs_mem hu₂_mem hu₂_gt
    have hsub : Icc u₁ u₂ ⊆ Ioo a b := Icc_subset_Ioo hu₁_mem.1 hu₂_mem.2
    refine Filter.mem_of_superset (Ioo_mem_nhds ht₁ ht₂) fun t' ht' ↦ ?_
    have himg : t' ∈ tFun '' Ioo u₁ u₂ :=
      intermediate_value_Ioo (hu₁_lt.trans hu₂_gt).le (ht_cont.mono hsub) ht'
    rcases himg with ⟨s', hs', rfl⟩
    exact ⟨s', Ioo_subset_Ioo hu₁_mem.1.le hu₂_mem.2.le hs', rfl⟩
  have hτ_cont : ContinuousAt τ t := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let s := τ t
    have hs_mem : s ∈ Ioo a b := hτ_mem
    let u₁ := max ((a + s) / 2) (s - ε / 2)
    let u₂ := min ((s + b) / 2) (s + ε / 2)
    have hu₁_lt : u₁ < s := max_lt (by linarith [hs_mem.1]) (by linarith)
    have hu₂_gt : s < u₂ := lt_min (by linarith [hs_mem.2]) (by linarith)
    have hu₁_mem : u₁ ∈ Ioo a b :=
      ⟨lt_of_lt_of_le (by linarith [hs_mem.1]) (le_max_left _ _), hu₁_lt.trans hs_mem.2⟩
    have hu₂_mem : u₂ ∈ Ioo a b :=
      ⟨hs_mem.1.trans hu₂_gt, lt_of_le_of_lt (min_le_left _ _) (by linarith [hs_mem.2])⟩
    have hts : tFun s = t := hright t ht
    have ht₁ : tFun u₁ < t := by rw [← hts]; exact ht_mono hu₁_mem hs_mem hu₁_lt
    have ht₂ : t < tFun u₂ := by rw [← hts]; exact ht_mono hs_mem hu₂_mem hu₂_gt
    have hsub : Icc u₁ u₂ ⊆ Ioo a b := Icc_subset_Ioo hu₁_mem.1 hu₂_mem.2
    refine ⟨min (t - tFun u₁) (tFun u₂ - t), lt_min (sub_pos.mpr ht₁) (sub_pos.mpr ht₂), ?_⟩
    intro t' ht'
    rw [Real.dist_eq, abs_lt] at ht'
    have hlt_min : -(t - tFun u₁) < t' - t :=
      lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht'.1
    have hlt_max : t' - t < tFun u₂ - t := lt_of_lt_of_le ht'.2 (min_le_right _ _)
    have ht'_mem : t' ∈ Ioo (tFun u₁) (tFun u₂) := ⟨by linarith, by linarith⟩
    have hivt : t' ∈ tFun '' Ioo u₁ u₂ :=
      intermediate_value_Ioo (hu₁_lt.trans hu₂_gt).le (ht_cont.mono hsub) ht'_mem
    rcases hivt with ⟨s', hs', rfl⟩
    have hs'_ab : s' ∈ Ioo a b := Ioo_subset_Ioo hu₁_mem.1.le hu₂_mem.2.le hs'
    rw [hleft s' hs'_ab, Real.dist_eq, abs_lt]
    have h1 : s - ε / 2 < s' := lt_of_le_of_lt (le_max_right _ _) hs'.1
    have h2 : s' < s + ε / 2 := lt_of_lt_of_le hs'.2 (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hev : ∀ᶠ x in 𝓝 t, tFun (τ x) = x := Filter.eventually_of_mem hJ_nhds hright
  have hτ_deriv : HasDerivAt τ ‖deriv α (τ t)‖⁻¹ t :=
    (ht_deriv (τ t) hτ_mem).of_local_left_inverse hτ_cont hnorm_pos.ne' hev
  have hcomp : HasDerivAt (α ∘ τ) (‖deriv α (τ t)‖⁻¹ • deriv α (τ t)) t :=
    (hdiff (τ t) hτ_mem).hasDerivAt.scomp t hτ_deriv
  rw [hcomp.deriv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ hnorm_pos.ne']

/-- Cosine of the angle between two vectors in `ℝ³` (Equation `(4)`). -/
theorem cos_angle_eq_inner_div_norm (u v : ℝ³) :
    Real.cos (InnerProductGeometry.angle u v) = ⟪u, v⟫ / (‖u‖ * ‖v‖) :=
  InnerProductGeometry.cos_angle u v

/-- Angle recovery from Equation `(4)` when `0 ≤ φ ≤ π`. -/
theorem angle_eq_of_cos_eq {u v : ℝ³} {φ : ℝ} (hφ0 : 0 ≤ φ) (hφπ : φ ≤ π)
    (hcos : Real.cos φ = ⟪u, v⟫ / (‖u‖ * ‖v‖)) :
    InnerProductGeometry.angle u v = φ := by
  rw [InnerProductGeometry.angle, ← hcos, Real.arccos_cos hφ0 hφπ]

end EuclideanCurves

/-! ### Geometric construction and parametrization of twisted surfaces -/

section TwistedSurfaceParam

/-- Rotation in the `xz`-plane by angle `θ`, fixing the `y`-axis:
`(x₀, x₁, x₂) ↦ (x₀ cos θ - x₂ sin θ, x₁, x₀ sin θ + x₂ cos θ)`. -/
def rotXZ (θ : ℝ) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun x := toLp 2 ![cos θ * x 0 - sin θ * x 2, x 1, sin θ * x 0 + cos θ * x 2]
  invFun x := toLp 2 ![cos θ * x 0 + sin θ * x 2, x 1, -sin θ * x 0 + cos θ * x 2]
  left_inv x := by
    ext k; fin_cases k
    · dsimp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ
    · rfl
    · dsimp; linear_combination x 2 * Real.cos_sq_add_sin_sq θ
  right_inv x := by
    ext k; fin_cases k
    · dsimp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ
    · rfl
    · dsimp; linear_combination x 2 * Real.cos_sq_add_sin_sq θ
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c x := by ext k; fin_cases k <;> simp <;> ring
  norm_map' x := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (cos θ * x 0 - sin θ * x 2) ^ 2 + x 1 ^ 2 +
      (sin θ * x 0 + cos θ * x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    nlinarith [Real.cos_sq_add_sin_sq θ]

@[simp, grind =]
theorem rotXZ_apply_zero (θ : ℝ) (x : ℝ³) :
    rotXZ θ x 0 = cos θ * x 0 - sin θ * x 2 := by
  rw [rotXZ]; rfl

@[simp, grind =]
theorem rotXZ_apply_one (θ : ℝ) (x : ℝ³) :
    rotXZ θ x 1 = x 1 := by
  rw [rotXZ]; rfl

@[simp, grind =]
theorem rotXZ_apply_two (θ : ℝ) (x : ℝ³) :
    rotXZ θ x 2 = sin θ * x 0 + cos θ * x 2 := by
  rw [rotXZ]; rfl

/-- Rotation around the line through `(a, 0, 0)` parallel to the `y`-axis by angle `θ`
in the `xz`-plane. -/
def rotYLine (a θ : ℝ) (p : ℝ³) : ℝ³ :=
  toLp 2 ![a + (p 0 - a) * cos θ - p 2 * sin θ, p 1,
    (p 0 - a) * sin θ + p 2 * cos θ]

/-- Defining formula for `rotYLine`. -/
theorem rotYLine_def (a θ : ℝ) (p : ℝ³) :
    rotYLine a θ p = toLp 2 ![a + (p 0 - a) * cos θ - p 2 * sin θ, p 1,
      (p 0 - a) * sin θ + p 2 * cos θ] := by
  rw [rotYLine]

@[simp]
theorem rotYLine_apply_zero (a θ : ℝ) (p : ℝ³) :
    rotYLine a θ p 0 = a + (p 0 - a) * cos θ - p 2 * sin θ := by
  rw [rotYLine_def]; rfl

@[simp]
theorem rotYLine_apply_one (a θ : ℝ) (p : ℝ³) :
    rotYLine a θ p 1 = p 1 := by
  rw [rotYLine_def]; rfl

@[simp]
theorem rotYLine_apply_two (a θ : ℝ) (p : ℝ³) :
    rotYLine a θ p 2 = (p 0 - a) * sin θ + p 2 * cos θ := by
  rw [rotYLine_def]; rfl

/-- `rotYLine a θ` is the conjugate of `rotXZ θ` by translation to `(a, 0, 0)`. -/
theorem rotYLine_eq_add_rotXZ (a θ : ℝ) (p : ℝ³) :
    rotYLine a θ p = toLp 2 ![a, 0, 0] + rotXZ θ (p - toLp 2 ![a, 0, 0]) := by
  ext k; fin_cases k <;> simp <;> ring

/-- Parametrization of a **twisted surface** in `ℝ³` with planar profile curve
`α(y) = (f(y), 0, g(y))`, axis offset `a`, and twist rate `b` (Equation `(5)`). -/
def twistedSurface (f g : ℝ → ℝ) (a b : ℝ) (p : ℝ²) : ℝ³ :=
  toLp 2 ![
    (a + f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0)) * cos (p 0),
    (a + f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0)) * sin (p 0),
    f (p 1) * sin (b * p 0) + g (p 1) * cos (b * p 0)
  ]

/-- Defining formula for `twistedSurface`. -/
theorem twistedSurface_def (f g : ℝ → ℝ) (a b : ℝ) (p : ℝ²) :
    twistedSurface f g a b p = toLp 2 ![
      (a + f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0)) * cos (p 0),
      (a + f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0)) * sin (p 0),
      f (p 1) * sin (b * p 0) + g (p 1) * cos (b * p 0)
    ] := by
  rw [twistedSurface]

@[simp]
theorem twistedSurface_apply_zero (f g : ℝ → ℝ) (a b : ℝ) (p : ℝ²) :
    twistedSurface f g a b p 0 =
      (a + f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0)) * cos (p 0) := by
  rw [twistedSurface_def]; rfl

@[simp]
theorem twistedSurface_apply_one (f g : ℝ → ℝ) (a b : ℝ) (p : ℝ²) :
    twistedSurface f g a b p 1 =
      (a + f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0)) * sin (p 0) := by
  rw [twistedSurface_def]; rfl

@[simp]
theorem twistedSurface_apply_two (f g : ℝ → ℝ) (a b : ℝ) (p : ℝ²) :
    twistedSurface f g a b p 2 = f (p 1) * sin (b * p 0) + g (p 1) * cos (b * p 0) := by
  rw [twistedSurface_def]; rfl

/-- Geometric construction of `twistedSurface` (Equation `(5)`): rotate the shifted profile
curve `(a + f(y), 0, g(y))` around `(a, 0, 0) + ℝ e₁` by angle `b x`, and then rotate around the
`z`-axis by angle `x` via `ParametricSurface.rotationZ`. -/
theorem twistedSurface_eq_rotations (f g : ℝ → ℝ) (a b : ℝ) (p : ℝ²) :
    twistedSurface f g a b p =
      rotationZ (p 0) (rotYLine a (b * p 0) (toLp 2 ![a + f (p 1), 0, g (p 1)])) := by
  ext k; fin_cases k <;> simp <;> ring

/-- When `b = 0`, `twistedSurface` reduces to a surface of revolution around the `z`-axis. -/
theorem twistedSurface_zero_twist (f g : ℝ → ℝ) (a : ℝ) (p : ℝ²) :
    twistedSurface f g a 0 p = rotationZ (p 0) (toLp 2 ![a + f (p 1), 0, g (p 1)]) := by
  ext k; fin_cases k <;> simp <;> ring

/-- Coordinate formula for the `b = 0` surface of revolution. -/
theorem twistedSurface_zero_twist_apply (f g : ℝ → ℝ) (a : ℝ) (p : ℝ²) :
    twistedSurface f g a 0 p =
      toLp 2 ![(a + f (p 1)) * cos (p 0), (a + f (p 1)) * sin (p 0), g (p 1)] := by
  ext k; fin_cases k <;> simp

end TwistedSurfaceParam

/-! ### Coordinate tangents and first fundamental form coefficients `(6y)` -/

section FirstFundamentalForm

/-- Closed-form expression for `g₁₁ = ⟨T_x, T_x⟩` of a twisted surface (Equation `(6y)`). -/
def twistedG11 (f g : ℝ → ℝ) (a b x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 * a ^ 2 + (1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
    (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2 - 4 * a * g y * sin (b * x) +
    4 * f y * cos (b * x) * (a - g y * sin (b * x)))

/-- Defining formula for `twistedG11`. -/
theorem twistedG11_def (f g : ℝ → ℝ) (a b x y : ℝ) :
    twistedG11 f g a b x y =
      (1 / 2 : ℝ) * (2 * a ^ 2 + (1 + 2 * b ^ 2 + cos (2 * b * x)) * f y ^ 2 +
        (1 + 2 * b ^ 2 - cos (2 * b * x)) * g y ^ 2 - 4 * a * g y * sin (b * x) +
        4 * f y * cos (b * x) * (a - g y * sin (b * x))) := by
  rw [twistedG11]

/-- Closed-form expression for `g₁₂ = g₂₁ = ⟨T_x, T_y⟩` (Equation `(6y)`). -/
def twistedG12 (f g : ℝ → ℝ) (f' g' b y : ℝ) : ℝ :=
  b * (f y * g' - f' * g y)

/-- Defining formula for `twistedG12`. -/
theorem twistedG12_def (f g : ℝ → ℝ) (f' g' b y : ℝ) :
    twistedG12 f g f' g' b y = b * (f y * g' - f' * g y) := by
  rw [twistedG12]

/-- Closed-form expression for `g₂₂ = ⟨T_y, T_y⟩` (Equation `(6y)`). -/
def twistedG22 (f' g' : ℝ) : ℝ := f' ^ 2 + g' ^ 2

/-- Defining formula for `twistedG22`. -/
theorem twistedG22_def (f' g' : ℝ) : twistedG22 f' g' = f' ^ 2 + g' ^ 2 := by
  rw [twistedG22]

/-- Sum-of-squares simplification of `twistedG11`:
`g₁₁ = (a + f(y) cos(bx) - g(y) sin(bx))² + b² (f(y)² + g(y)²)`. -/
theorem twistedG11_eq (f g : ℝ → ℝ) (a b x y : ℝ) :
    twistedG11 f g a b x y =
      (a + f y * cos (b * x) - g y * sin (b * x)) ^ 2 + b ^ 2 * (f y ^ 2 + g y ^ 2) := by
  rw [twistedG11_def]
  have hcos2 : cos (2 * b * x) = cos (b * x) ^ 2 - sin (b * x) ^ 2 := by
    rw [show 2 * b * x = 2 * (b * x) by ring, Real.cos_two_mul]
    linear_combination Real.cos_sq_add_sin_sq (b * x)
  rw [hcos2]
  linear_combination -((f y ^ 2 + g y ^ 2) / 2) * (Real.cos_sq_add_sin_sq (b * x))

/-- `twistedG11` is everywhere nonnegative. -/
theorem twistedG11_nonneg (f g : ℝ → ℝ) (a b x y : ℝ) :
    0 ≤ twistedG11 f g a b x y := by
  rw [twistedG11_eq]; positivity

/-- `twistedG22` is everywhere nonnegative. -/
theorem twistedG22_nonneg (f' g' : ℝ) : 0 ≤ twistedG22 f' g' := by
  rw [twistedG22_def]; positivity

/-- Sum-of-squares factorization of the metric determinant `g₁₁ g₂₂ - g₁₂²`. -/
theorem twistedDiscr_eq (f g : ℝ → ℝ) (f' g' a b x y : ℝ) :
    twistedG11 f g a b x y * twistedG22 f' g' - twistedG12 f g f' g' b y ^ 2 =
      (a + f y * cos (b * x) - g y * sin (b * x)) ^ 2 * (f' ^ 2 + g' ^ 2) +
        b ^ 2 * (f y * f' + g y * g') ^ 2 := by
  rw [twistedG11_eq, twistedG12_def, twistedG22_def]
  ring

/-- The metric discriminant `g₁₁ g₂₂ - g₁₂²` of a twisted surface is always nonnegative. -/
theorem twistedDiscr_nonneg (f g : ℝ → ℝ) (f' g' a b x y : ℝ) :
    0 ≤ twistedG11 f g a b x y * twistedG22 f' g' - twistedG12 f g f' g' b y ^ 2 := by
  rw [twistedDiscr_eq]; positivity

/-- Fréchet derivative of `twistedSurface f g a b` at `p` when `f` and `g` are differentiable
at `p 1`. -/
theorem hasFDerivAt_twistedSurface {f g : ℝ → ℝ} {f' g' a b : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 1)) (hg : HasDerivAt g g' (p 1)) :
    let r := a + f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0)
    let z := f (p 1) * sin (b * p 0) + g (p 1) * cos (b * p 0)
    let rx := -b * z
    let zx := b * (f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0))
    let ry := f' * cos (b * p 0) - g' * sin (b * p 0)
    let zy := f' * sin (b * p 0) + g' * cos (b * p 0)
    let Tx : ℝ³ := toLp 2 ![rx * cos (p 0) - r * sin (p 0),
      rx * sin (p 0) + r * cos (p 0), zx]
    let Ty : ℝ³ := toLp 2 ![ry * cos (p 0), ry * sin (p 0), zy]
    HasFDerivAt (twistedSurface f g a b)
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight Tx +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight Ty) p := by
  intro r z rx zx ry zy Tx Ty
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hP0 : HasFDerivAt (fun q : ℝ² ↦ q 0) P0 p := P0.hasFDerivAt
  have hP1 : HasFDerivAt (fun q : ℝ² ↦ q 1) P1 p := P1.hasFDerivAt
  have hbx : HasFDerivAt (fun q : ℝ² ↦ b * q 0) (b • P0) p := hP0.const_mul b
  have hcbx : HasFDerivAt (fun q : ℝ² ↦ cos (b * q 0)) (-sin (b * p 0) • (b • P0)) p := by
    simpa [smul_smul] using hbx.cos
  have hsbx : HasFDerivAt (fun q : ℝ² ↦ sin (b * q 0)) (cos (b * p 0) • (b • P0)) p := by
    simpa [smul_smul] using hbx.sin
  have hcx : HasFDerivAt (fun q : ℝ² ↦ cos (q 0)) (-sin (p 0) • P0) p := hP0.cos
  have hsx : HasFDerivAt (fun q : ℝ² ↦ sin (q 0)) (cos (p 0) • P0) p := hP0.sin
  have hf_comp : HasFDerivAt (fun q : ℝ² ↦ f (q 1)) (f' • P1) p :=
    (hf.hasFDerivAt.comp p hP1).congr_fderiv (by ext v; simp [mul_comm])
  have hg_comp : HasFDerivAt (fun q : ℝ² ↦ g (q 1)) (g' • P1) p :=
    (hg.hasFDerivAt.comp p hP1).congr_fderiv (by ext v; simp [mul_comm])
  have hr : HasFDerivAt (fun q : ℝ² ↦ a + f (q 1) * cos (b * q 0) - g (q 1) * sin (b * q 0))
      (rx • P0 + ry • P1) p := by
    have h1 := hf_comp.mul hcbx
    have h2 := hg_comp.mul hsbx
    convert ((hasFDerivAt_const a p).add h1).sub h2 using 1
    ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul, P0, P1,
      PiLp.proj_apply, rx, ry, z]
    ring
  have hz : HasFDerivAt (fun q : ℝ² ↦ f (q 1) * sin (b * q 0) + g (q 1) * cos (b * q 0))
      (zx • P0 + zy • P1) p := by
    convert (hf_comp.mul hsbx).add (hg_comp.mul hcbx) using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, P0, P1, PiLp.proj_apply, zx, zy]
    ring
  have hc0 : HasFDerivAt (fun q : ℝ² ↦ twistedSurface f g a b q 0)
      ((rx * cos (p 0) - r * sin (p 0)) • P0 + (ry * cos (p 0)) • P1) p := by
    have hm := hr.mul hcx
    have hfn : (fun q : ℝ² ↦ twistedSurface f g a b q 0) =
        fun q ↦ (a + f (q 1) * cos (b * q 0) - g (q 1) * sin (b * q 0)) * cos (q 0) := by
      funext q; simp
    rw [hfn]
    convert hm using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, P0, P1, PiLp.proj_apply, r]
    ring
  have hc1 : HasFDerivAt (fun q : ℝ² ↦ twistedSurface f g a b q 1)
      ((rx * sin (p 0) + r * cos (p 0)) • P0 + (ry * sin (p 0)) • P1) p := by
    have hm := hr.mul hsx
    have hfn : (fun q : ℝ² ↦ twistedSurface f g a b q 1) =
        fun q ↦ (a + f (q 1) * cos (b * q 0) - g (q 1) * sin (b * q 0)) * sin (q 0) := by
      funext q; simp
    rw [hfn]
    convert hm using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, P0, P1, PiLp.proj_apply, r]
    ring
  have hc2 : HasFDerivAt (fun q : ℝ² ↦ twistedSurface f g a b q 2)
      (zx • P0 + zy • P1) p := by
    have hfn : (fun q : ℝ² ↦ twistedSurface f g a b q 2) =
        fun q ↦ f (q 1) * sin (b * q 0) + g (q 1) * cos (b * q 0) := by
      funext q; simp
    rw [hfn]; exact hz
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : twistedSurface f g a b = fun q ↦
      twistedSurface f g a b q 0 • e0 + twistedSurface f g a b q 1 • e1 +
        twistedSurface f g a b q 2 • e2 := by
    funext q; ext k; fin_cases k <;> simp [e0, e1, e2]
  rw [hfun]
  convert ((hc0.smul_const e0).add (hc1.smul_const e1)).add (hc2.smul_const e2) using 1
  ext v k
  fin_cases k <;> simp [P0, P1, e0, e1, e2, Tx, Ty] <;> ring

/-- Coordinate tangent vector `T_x` of `twistedSurface f g a b` at `p`. -/
theorem paramTangent_twistedSurface_zero {f g : ℝ → ℝ} {f' g' a b : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 1)) (hg : HasDerivAt g g' (p 1)) :
    let r := a + f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0)
    let z := f (p 1) * sin (b * p 0) + g (p 1) * cos (b * p 0)
    let rx := -b * z
    let zx := b * (f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0))
    paramTangent (twistedSurface f g a b) p 0 =
      toLp 2 ![rx * cos (p 0) - r * sin (p 0), rx * sin (p 0) + r * cos (p 0), zx] := by
  intro r z rx zx
  rw [paramTangent_def, (hasFDerivAt_twistedSurface hf hg).fderiv]
  ext k; fin_cases k <;> simp [r, z, rx, zx]

/-- Coordinate tangent vector `T_y` of `twistedSurface f g a b` at `p`. -/
theorem paramTangent_twistedSurface_one {f g : ℝ → ℝ} {f' g' a b : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 1)) (hg : HasDerivAt g g' (p 1)) :
    let ry := f' * cos (b * p 0) - g' * sin (b * p 0)
    let zy := f' * sin (b * p 0) + g' * cos (b * p 0)
    paramTangent (twistedSurface f g a b) p 1 =
      toLp 2 ![ry * cos (p 0), ry * sin (p 0), zy] := by
  intro ry zy
  rw [paramTangent_def, (hasFDerivAt_twistedSurface hf hg).fderiv]
  ext k; fin_cases k <;> simp [ry, zy]

/-- First fundamental form coefficient `g₁₁` (Equation `(6y)`). -/
theorem firstFundForm_twistedSurface_zero_zero {f g : ℝ → ℝ} {f' g' a b : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 1)) (hg : HasDerivAt g g' (p 1)) :
    firstFundForm (twistedSurface f g a b) p 0 0 =
      twistedG11 f g a b (p 0) (p 1) := by
  rw [firstFundForm_apply, paramTangent_twistedSurface_zero hf hg, inner_eq_sum_three,
    twistedG11_eq]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    ((a + f (p 1) * cos (b * p 0) - g (p 1) * sin (b * p 0)) ^ 2 +
      b ^ 2 * (f (p 1) * sin (b * p 0) + g (p 1) * cos (b * p 0)) ^ 2) *
      (Real.cos_sq_add_sin_sq (p 0)) +
    b ^ 2 * (f (p 1) ^ 2 + g (p 1) ^ 2) * (Real.cos_sq_add_sin_sq (b * p 0))

/-- First fundamental form coefficient `g₁₂` (Equation `(6y)`). -/
theorem firstFundForm_twistedSurface_zero_one {f g : ℝ → ℝ} {f' g' a b : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 1)) (hg : HasDerivAt g g' (p 1)) :
    firstFundForm (twistedSurface f g a b) p 0 1 =
      twistedG12 f g f' g' b (p 1) := by
  rw [firstFundForm_apply, paramTangent_twistedSurface_zero hf hg,
    paramTangent_twistedSurface_one hf hg, inner_eq_sum_three, twistedG12_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    (-b * (f (p 1) * sin (b * p 0) + g (p 1) * cos (b * p 0)) *
      (f' * cos (b * p 0) - g' * sin (b * p 0))) *
      (Real.cos_sq_add_sin_sq (p 0)) +
    b * (f (p 1) * g' - f' * g (p 1)) * (Real.cos_sq_add_sin_sq (b * p 0))

/-- First fundamental form coefficient `g₂₁ = g₁₂` (Equation `(6y)`). -/
theorem firstFundForm_twistedSurface_one_zero {f g : ℝ → ℝ} {f' g' a b : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 1)) (hg : HasDerivAt g g' (p 1)) :
    firstFundForm (twistedSurface f g a b) p 1 0 =
      twistedG12 f g f' g' b (p 1) := by
  rw [firstFundForm_apply, real_inner_comm, ← firstFundForm_apply,
    firstFundForm_twistedSurface_zero_one hf hg]

/-- First fundamental form coefficient `g₂₂` (Equation `(6y)`). -/
theorem firstFundForm_twistedSurface_one_one {f g : ℝ → ℝ} {f' g' a b : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 1)) (hg : HasDerivAt g g' (p 1)) :
    firstFundForm (twistedSurface f g a b) p 1 1 = twistedG22 f' g' := by
  rw [firstFundForm_apply, paramTangent_twistedSurface_one hf hg, inner_eq_sum_three,
    twistedG22_def]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    (f' * cos (b * p 0) - g' * sin (b * p 0)) ^ 2 * (Real.cos_sq_add_sin_sq (p 0)) +
    (f' ^ 2 + g' ^ 2) * (Real.cos_sq_add_sin_sq (b * p 0))

/-- Determinant of `firstFundForm (twistedSurface f g a b) p` equals `g₁₁ g₂₂ - g₁₂²`. -/
theorem det_firstFundForm_twistedSurface {f g : ℝ → ℝ} {f' g' a b : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 1)) (hg : HasDerivAt g g' (p 1)) :
    (firstFundForm (twistedSurface f g a b) p).det =
      twistedG11 f g a b (p 0) (p 1) * twistedG22 f' g' -
        twistedG12 f g f' g' b (p 1) ^ 2 := by
  rw [Matrix.det_fin_two, firstFundForm_twistedSurface_zero_zero hf hg,
    firstFundForm_twistedSurface_zero_one hf hg,
    firstFundForm_twistedSurface_one_zero hf hg,
    firstFundForm_twistedSurface_one_one hf hg]
  ring

/-- Squared norm of `normalCross (twistedSurface f g a b) p` equals `g₁₁ g₂₂ - g₁₂²`. -/
theorem norm_sq_normalCross_twistedSurface {f g : ℝ → ℝ} {f' g' a b : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 1)) (hg : HasDerivAt g g' (p 1)) :
    ‖normalCross (twistedSurface f g a b) p‖ ^ 2 =
      twistedG11 f g a b (p 0) (p 1) * twistedG22 f' g' -
        twistedG12 f g f' g' b (p 1) ^ 2 := by
  rw [← firstFundForm_det_eq_norm_sq_normalCross, det_firstFundForm_twistedSurface hf hg]

end FirstFundamentalForm

/-! ### Line element `(7)`–`(8)` and arc length `(9)` on twisted surfaces -/

section LineElementAndArcLength

/-- Quadratic line element formula `ds² = g₁₁ dx² + 2 g₁₂ dx dy + g₂₂ dy²` for any parametric
surface `σ : ℝ² → ℝ³` (Equation `(7)`). -/
theorem firstFundForm_quadratic (σ : ℝ² → ℝ³) (p v : ℝ²) :
    ‖fderiv ℝ σ p v‖ ^ 2 =
      firstFundForm σ p 0 0 * v 0 ^ 2 + 2 * firstFundForm σ p 0 1 * v 0 * v 1 +
        firstFundForm σ p 1 1 * v 1 ^ 2 := by
  have hsym : firstFundForm σ p 1 0 = firstFundForm σ p 0 1 :=
    ((firstFundForm_isSymm σ p).apply 1 0).symm
  rw [← real_inner_self_eq_norm_sq, fderiv_apply_fin_two]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ← firstFundForm_apply, hsym]
  ring

/-- Chain rule for a curve `t ↦ twistedSurface f g a b (toLp 2 ![x t, y t])` on a twisted
surface. -/
theorem hasDerivAt_curveOnSurface {f g x y : ℝ → ℝ} {f' g' x' y' a b t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hf : HasDerivAt f f' (y t)) (hg : HasDerivAt g g' (y t)) :
    let p : ℝ² := toLp 2 ![x t, y t]
    HasDerivAt (fun s ↦ twistedSurface f g a b (toLp 2 ![x s, y s]))
      (x' • paramTangent (twistedSurface f g a b) p 0 +
        y' • paramTangent (twistedSurface f g a b) p 1) t := by
  intro p
  have hq : HasDerivAt (fun s : ℝ ↦ (toLp 2 ![x s, y s] : ℝ²)) (toLp 2 ![x', y']) t := by
    let e0 : ℝ² := EuclideanSpace.single 0 1
    let e1 : ℝ² := EuclideanSpace.single 1 1
    have hfun : (fun s : ℝ ↦ (toLp 2 ![x s, y s] : ℝ²)) = fun s ↦ x s • e0 + y s • e1 := by
      funext s; ext k; fin_cases k <;> simp [e0, e1]
    rw [hfun]
    convert (hx.smul_const e0).add (hy.smul_const e1) using 1
    ext k; fin_cases k <;> simp [e0, e1]
  have hT := (hasFDerivAt_twistedSurface (a := a) (b := b) (p := p) hf hg).comp_hasDerivAt t hq
  rw [← (hasFDerivAt_twistedSurface (a := a) (b := b) (p := p) hf hg).fderiv] at hT
  refine hT.congr_deriv ?_
  rw [fderiv_apply_fin_two]
  simp [p]

/-- First fundamental form line element along a curve on `twistedSurface` (Equation `(8)`). -/
theorem twistedSurface_lineElement {f g x y : ℝ → ℝ} {f' g' x' y' a b t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hf : HasDerivAt f f' (y t)) (hg : HasDerivAt g g' (y t)) :
    ‖deriv (fun s ↦ twistedSurface f g a b (toLp 2 ![x s, y s])) t‖ ^ 2 =
      twistedG11 f g a b (x t) (y t) * x' ^ 2 +
        2 * twistedG12 f g f' g' b (y t) * x' * y' +
          twistedG22 f' g' * y' ^ 2 := by
  let p : ℝ² := toLp 2 ![x t, y t]
  have hγ := hasDerivAt_curveOnSurface (a := a) (b := b) hx hy hf hg
  have hT := hasFDerivAt_twistedSurface (a := a) (b := b) (p := p) hf hg
  rw [hγ.deriv]
  have hvec : x' • paramTangent (twistedSurface f g a b) p 0 +
      y' • paramTangent (twistedSurface f g a b) p 1 =
      fderiv ℝ (twistedSurface f g a b) p (toLp 2 ![x', y']) := by
    rw [fderiv_apply_fin_two]; simp
  rw [hvec, firstFundForm_quadratic,
    firstFundForm_twistedSurface_zero_zero (p := p) hf hg,
    firstFundForm_twistedSurface_zero_one (p := p) hf hg,
    firstFundForm_twistedSurface_one_one (p := p) hf hg]
  simp [p]

/-- Speed `‖γ'(t)‖` of a curve on `twistedSurface` (Equations `(8)`–`(9)`). -/
theorem norm_deriv_curveOnSurface_eq {f g x y : ℝ → ℝ} {f' g' x' y' a b t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hf : HasDerivAt f f' (y t)) (hg : HasDerivAt g g' (y t)) :
    ‖deriv (fun s ↦ twistedSurface f g a b (toLp 2 ![x s, y s])) t‖ =
      √(twistedG11 f g a b (x t) (y t) * x' ^ 2 +
        2 * twistedG12 f g f' g' b (y t) * x' * y' +
          twistedG22 f' g' * y' ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), twistedSurface_lineElement hx hy hf hg]

/-- Arc-length formula for a graph curve `x ↦ twistedSurface f g a b (toLp 2 ![x, y x])`
between `x₁` and `x₂` (Equation `(9)`). -/
theorem arcLength_twistedSurface_xParam {f g y f' g' y' : ℝ → ℝ} {a b x₁ x₂ : ℝ}
    (hy : ∀ x ∈ uIcc x₁ x₂, HasDerivAt y (y' x) x)
    (hf : ∀ x ∈ uIcc x₁ x₂, HasDerivAt f (f' (y x)) (y x))
    (hg : ∀ x ∈ uIcc x₁ x₂, HasDerivAt g (g' (y x)) (y x)) :
    |arcLength (fun x ↦ twistedSurface f g a b (toLp 2 ![x, y x])) x₁ x₂| =
      |∫ x in x₁..x₂, √(twistedG11 f g a b x (y x) +
        2 * twistedG12 f g (f' (y x)) (g' (y x)) b (y x) * y' x +
          twistedG22 (f' (y x)) (g' (y x)) * y' x ^ 2)| := by
  rw [arcLength_def]
  congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have hnorm := norm_deriv_curveOnSurface_eq (a := a) (b := b)
    (hasDerivAt_id x) (hy x hx) (hf x hx) (hg x hx)
  simpa using hnorm

/-- Arc-length formula for a `y`-parametrized curve
`y ↦ twistedSurface f g a b (toLp 2 ![x y, y])` between `y₁` and `y₂`. -/
theorem arcLength_twistedSurface_yParam {f g x f' g' x' : ℝ → ℝ} {a b y₁ y₂ : ℝ}
    (hx : ∀ y ∈ uIcc y₁ y₂, HasDerivAt x (x' y) y)
    (hf : ∀ y ∈ uIcc y₁ y₂, HasDerivAt f (f' y) y)
    (hg : ∀ y ∈ uIcc y₁ y₂, HasDerivAt g (g' y) y) :
    |arcLength (fun y ↦ twistedSurface f g a b (toLp 2 ![x y, y])) y₁ y₂| =
      |∫ y in y₁..y₂, √(twistedG11 f g a b (x y) y * x' y ^ 2 +
        2 * twistedG12 f g (f' y) (g' y) b y * x' y +
          twistedG22 (f' y) (g' y))| := by
  rw [arcLength_def]
  congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  have hnorm := norm_deriv_curveOnSurface_eq (a := a) (b := b)
    (hx y hy) (hasDerivAt_id y) (hf y hy) (hg y hy)
  simpa using hnorm

end LineElementAndArcLength

end

end Papers.arxiv_2111_10185
