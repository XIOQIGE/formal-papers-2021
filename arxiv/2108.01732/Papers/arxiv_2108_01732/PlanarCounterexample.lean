module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Morales-Amaya, J. Jerónimo-Castro, D.
   J. Verdusco-Hernández, "A characterization of centrally symmetric convex bodies in terms of
   visual cones", arXiv:2108.01732, https://arxiv.org/abs/2108.01732, DOI:
   https://doi.org/10.1515/advgeom-2022-0006. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_2108_01732.SupportDoubleCone

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Planar Orthoptic Counterexample (Remark 2) and Non-Smooth 3D Lens Witness

Dimension sharpness ($n = 2$ failure) for Morales-Amaya, Jerónimo-Castro, and Verdusco-Hernández,
*A characterization of centrally symmetric convex bodies in terms of visual cones*
(`conos_simetricos.tex:278`, Remark 2), together with an explicit non-smooth, non-ellipsoid
three-dimensional lens witness ($n = 3$) satisfying all hypotheses of Theorem 1 under standard
Lean axioms.

## Main declarations

- `planarUnit`, `planarSupportFun`, `planarAsymBody`, `planarOrthopticCurve`: the planar
  3-fold asymmetric strictly convex body $h(\theta) = 3 + \frac{1}{5}\cos(3\theta)$ and its
  $\pi/2$-orthoptic curve.
- `remark_two_planar_orthoptic_counterexample`: Remark 2 (`conos_simetricos.tex:278`) showing that
  in $\mathbb{R}^2$, all hypotheses of Theorem 1 hold (with pairwise congruent orthogonal-line
  support double-cones and nontrivial translate pairs along the orthoptic curve) while
  `planarAsymBody` is not centrally symmetric.
- `lensBody3D`, `joint_nonvacuous_nonSmooth_lens_3d`: non-smooth 3D symmetric lens witness with a
  circular sharp rim enclosed by `Metric.sphere 0 3`.
-/

public section

namespace Papers.arxiv_2108_01732

open Affine AffineSubspace Convex InnerProductSpace Metric Set Topology
open PaperLib.Convex (IsCentrallySymmetric)
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Planar 3-fold asymmetric strictly convex body and $\pi/2$-orthoptic curve -/

/-- Unit vector $(\cos\theta, \sin\theta) \in \mathbb{R}^2$. -/
noncomputable def planarUnit (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1

theorem planarUnit_def :
    planarUnit = fun θ : ℝ ↦
      Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1 := by
  funext θ; rw [planarUnit]

@[simp, grind =]
theorem planarUnit_apply (θ : ℝ) :
    planarUnit θ =
      Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1 := by
  rw [planarUnit]

/-- Support function $h(\theta) = 3 + \frac{1}{5}\cos(3\theta)$ of the planar counterexample. -/
noncomputable def planarSupportFun (θ : ℝ) : ℝ :=
  3 + (1 / 5 : ℝ) * Real.cos (3 * θ)

theorem planarSupportFun_def :
    planarSupportFun = fun θ : ℝ ↦ 3 + (1 / 5 : ℝ) * Real.cos (3 * θ) := by
  funext θ; rw [planarSupportFun]

@[simp, grind =]
theorem planarSupportFun_apply (θ : ℝ) :
    planarSupportFun θ = 3 + (1 / 5 : ℝ) * Real.cos (3 * θ) := by
  rw [planarSupportFun]

/-- Planar 3-fold asymmetric strictly convex body cut out by `planarSupportFun`. -/
noncomputable def planarAsymBody : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∀ θ : ℝ, ⟪planarUnit θ, z⟫ ≤ planarSupportFun θ}

theorem planarAsymBody_def :
    planarAsymBody = {z | ∀ θ : ℝ, ⟪planarUnit θ, z⟫ ≤ planarSupportFun θ} := by
  rw [planarAsymBody]

@[simp, grind =]
theorem mem_planarAsymBody_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ planarAsymBody ↔ ∀ θ : ℝ, ⟪planarUnit θ, z⟫ ≤ planarSupportFun θ := by
  rw [planarAsymBody, Set.mem_ofPred_eq]

/-- The $\pi/2$-orthoptic curve of `planarAsymBody`. -/
noncomputable def planarOrthopticCurve : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range fun θ : ℝ ↦
    planarSupportFun θ • planarUnit θ +
      planarSupportFun (θ + Real.pi / 2) • planarUnit (θ + Real.pi / 2)

theorem planarOrthopticCurve_def :
    planarOrthopticCurve =
      Set.range fun θ : ℝ ↦
        planarSupportFun θ • planarUnit θ +
          planarSupportFun (θ + Real.pi / 2) • planarUnit (θ + Real.pi / 2) := by
  rw [planarOrthopticCurve]

@[simp, grind =]
theorem mem_planarOrthopticCurve_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarOrthopticCurve ↔
      ∃ θ : ℝ,
        planarSupportFun θ • planarUnit θ +
          planarSupportFun (θ + Real.pi / 2) • planarUnit (θ + Real.pi / 2) = x := by
  rw [planarOrthopticCurve, Set.mem_range]

private noncomputable def planarDerivFun (θ : ℝ) : ℝ := -(3 / 5 : ℝ) * Real.sin (3 * θ)

private noncomputable def planarContactPt (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarSupportFun θ • planarUnit θ + planarDerivFun θ • planarUnit (θ + Real.pi / 2)

private noncomputable def planarOrthopticPt (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarSupportFun θ • planarUnit θ +
    planarSupportFun (θ + Real.pi / 2) • planarUnit (θ + Real.pi / 2)

private lemma inner_planarUnit (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarUnit θ, z⟫ = Real.cos θ * z 0 + Real.sin θ * z 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [planarUnit, mul_comm]

private lemma inner_planarUnit_planarUnit (φ θ : ℝ) :
    ⟪planarUnit φ, planarUnit θ⟫ = Real.cos (φ - θ) := by
  rw [inner_planarUnit, Real.cos_sub]
  simp [planarUnit]

private lemma inner_planarUnit_self (θ : ℝ) : ⟪planarUnit θ, planarUnit θ⟫ = 1 := by
  rw [inner_planarUnit_planarUnit, sub_self, Real.cos_zero]

private lemma norm_planarUnit (θ : ℝ) : ‖planarUnit θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_planarUnit_self, Real.sqrt_one]

private lemma inner_planarUnit_orth (θ : ℝ) :
    ⟪planarUnit θ, planarUnit (θ + Real.pi / 2)⟫ = 0 := by
  rw [inner_planarUnit_planarUnit, show θ - (θ + Real.pi / 2) = -(Real.pi / 2) by ring,
    Real.cos_neg, Real.cos_pi_div_two]

private lemma inner_planarBasis (θ a b : ℝ) :
    ⟪planarUnit θ, a • planarUnit θ + b • planarUnit (θ + Real.pi / 2)⟫ = a ∧
      ⟪planarUnit (θ + Real.pi / 2),
        a • planarUnit θ + b • planarUnit (θ + Real.pi / 2)⟫ = b := by
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (planarUnit θ) (planarUnit (θ + Real.pi / 2)),
    inner_planarUnit_self, inner_planarUnit_self, inner_planarUnit_orth]
  exact ⟨by ring, by ring⟩

private lemma planarUnit_add_pi (θ : ℝ) : planarUnit (θ + Real.pi) = -planarUnit θ := by
  ext i; fin_cases i <;> simp [planarUnit, Real.cos_add_pi, Real.sin_add_pi]

private lemma planarSupportFun_bounds (θ : ℝ) :
    (14 / 5 : ℝ) ≤ planarSupportFun θ ∧ planarSupportFun θ ≤ 16 / 5 :=
  ⟨by linarith [Real.neg_one_le_cos (3 * θ), planarSupportFun_apply θ],
    by linarith [Real.cos_le_one (3 * θ), planarSupportFun_apply θ]⟩

private lemma planarDerivFun_abs_le (θ : ℝ) : |planarDerivFun θ| ≤ 3 / 5 := by
  rw [planarDerivFun, abs_mul, show |-(3 / 5 : ℝ)| = 3 / 5 by norm_num]
  nlinarith [Real.abs_sin_le_one (3 * θ)]

private lemma eq_planarUnit_basis (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    z = ⟪planarUnit θ, z⟫ • planarUnit θ +
      ⟪planarUnit (θ + Real.pi / 2), z⟫ • planarUnit (θ + Real.pi / 2) := by
  have h0 := inner_planarUnit θ z
  have h1 : ⟪planarUnit (θ + Real.pi / 2), z⟫ =
      -Real.sin θ * z.ofLp 0 + Real.cos θ * z.ofLp 1 := by
    rw [inner_planarUnit, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i; fin_cases i <;>
    (rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h0, h1];
      simp [planarUnit_apply, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two])
  · linear_combination -z.ofLp 0 * hcs
  · linear_combination -z.ofLp 1 * hcs

private lemma exists_planarUnit_eq_of_mem_sphere {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ θ : ℝ, planarUnit θ = q := by
  have hnorm : ‖q‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hq, one_pow]
  have hsq : q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two] at hnorm
    simpa [Real.norm_eq_abs, sq_abs] using hnorm
  have hq0 : -1 ≤ q.ofLp 0 ∧ q.ofLp 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hsin : Real.sin (Real.arccos (q.ofLp 0)) = |q.ofLp 1| := by
    rw [Real.sin_arccos, show 1 - q.ofLp 0 ^ 2 = q.ofLp 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hq1 : 0 ≤ q.ofLp 1
  · refine ⟨Real.arccos (q.ofLp 0), ?_⟩
    ext i; fin_cases i <;>
      simp [planarUnit, Real.cos_arccos hq0.1 hq0.2, hsin, abs_of_nonneg hq1]
  · push Not at hq1
    refine ⟨-Real.arccos (q.ofLp 0), ?_⟩
    ext i; fin_cases i <;>
      simp [planarUnit, Real.cos_arccos hq0.1 hq0.2, hsin, abs_of_neg hq1]

/-! ### 2. Contact-point uniqueness and strict convexity of `planarAsymBody` -/

private lemma inner_planarContactPt (θ α : ℝ) :
    ⟪planarUnit (θ + α), planarContactPt θ⟫ =
      planarSupportFun θ * Real.cos α + planarDerivFun θ * Real.sin α := by
  dsimp [planarContactPt]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_planarUnit_planarUnit, inner_planarUnit_planarUnit,
    show θ + α - θ = α by ring,
    show θ + α - (θ + Real.pi / 2) = α - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]

private lemma support_gap_identity (θ α : ℝ) :
    planarSupportFun (θ + α) - ⟪planarUnit (θ + α), planarContactPt θ⟫ =
      (1 - Real.cos α) * (3 - (4 / 5 : ℝ) * (1 + Real.cos α) * Real.cos (3 * θ + α)) := by
  have hsin2 : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.cos_sq_add_sin_sq α]
  rw [inner_planarContactPt, planarSupportFun_apply, planarSupportFun_apply, planarDerivFun,
    show 3 * (θ + α) = 3 * θ + 3 * α by ring, Real.cos_add (3 * θ) (3 * α),
    Real.cos_add (3 * θ) α, Real.cos_three_mul α, Real.sin_three_mul α,
    show Real.sin α ^ 3 = Real.sin α * Real.sin α ^ 2 by ring, hsin2]
  ring

private lemma planarContactPt_mem (θ : ℝ) : planarContactPt θ ∈ planarAsymBody := by
  rw [mem_planarAsymBody_iff]; intro φ
  have hgap := support_gap_identity θ (φ - θ)
  rw [show θ + (φ - θ) = φ by ring] at hgap
  have h1 : 0 ≤ 1 - Real.cos (φ - θ) := by linarith [Real.cos_le_one (φ - θ)]
  have h2 : 0 ≤ 1 + Real.cos (φ - θ) := by linarith [Real.neg_one_le_cos (φ - θ)]
  have h3 : (1 + Real.cos (φ - θ)) * Real.cos (3 * θ + (φ - θ)) ≤ 2 :=
    (mul_le_mul_of_nonneg_left (Real.cos_le_one _) h2).trans
      (by linarith [Real.cos_le_one (φ - θ)])
  linarith [mul_nonneg h1 (show 0 ≤ 3 - (4 / 5 : ℝ) * (1 + Real.cos (φ - θ)) *
    Real.cos (3 * θ + (φ - θ)) by linarith)]

private lemma inner_planarContactPt_self (θ : ℝ) :
    ⟪planarUnit θ, planarContactPt θ⟫ = planarSupportFun θ :=
  (inner_planarBasis θ (planarSupportFun θ) (planarDerivFun θ)).1

private lemma eq_planarContactPt_of_mem_of_inner_eq {θ : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ planarAsymBody) (hEq : ⟪planarUnit θ, z⟫ = planarSupportFun θ) :
    z = planarContactPt θ := by
  let t : ℝ := ⟪planarUnit (θ + Real.pi / 2), z⟫
  suffices ht : t = planarDerivFun θ by
    rw [eq_planarUnit_basis θ z, hEq]; dsimp [planarContactPt]
    rw [show ⟪planarUnit (θ + Real.pi / 2), z⟫ = t from rfl, ht]
  by_contra hne
  have hbound : ∀ α : ℝ, (t - planarDerivFun θ) * Real.sin α ≤ 5 * (1 - Real.cos α) := by
    intro α
    have hzα := (mem_planarAsymBody_iff.mp hz) (θ + α)
    rw [eq_planarUnit_basis θ z, hEq, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, inner_planarUnit_planarUnit, inner_planarUnit_planarUnit,
      show θ + α - θ = α by ring,
      show θ + α - (θ + Real.pi / 2) = α - Real.pi / 2 by ring, Real.cos_sub_pi_div_two] at hzα
    have hgap := support_gap_identity θ α; rw [inner_planarContactPt] at hgap
    have h2 : 0 ≤ 1 + Real.cos α := by linarith [Real.neg_one_le_cos α]
    have hcos_ge : -2 ≤ (1 + Real.cos α) * Real.cos (3 * θ + α) :=
      (by linarith [Real.cos_le_one α] : -2 ≤ (1 + Real.cos α) * (-1)).trans
        (mul_le_mul_of_nonneg_left (Real.neg_one_le_cos _) h2)
    have hprod := mul_le_mul_of_nonneg_left
      (show 3 - (4 / 5 : ℝ) * (1 + Real.cos α) * Real.cos (3 * θ + α) ≤ 5 by linarith)
      (by linarith [Real.cos_le_one α] : 0 ≤ 1 - Real.cos α)
    change planarSupportFun θ * Real.cos α + t * Real.sin α ≤ planarSupportFun (θ + α) at hzα
    linarith
  let d : ℝ := |t - planarDerivFun θ|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp Real.continuous_sin.continuousAt (d / 10) (by positivity)
  let α : ℝ := min (1 / 2) (δ / 2)
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 2 := min_le_left _ _; have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_lt : Real.sin α < d / 10 := by
    have h := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]; linarith [min_le_right (1 / 2) (δ / 2)])
    rwa [Real.sin_zero, Real.dist_eq, sub_zero, abs_of_pos hsin_pos] at h
  have habs_sin : d * Real.sin α ≤ 5 * (1 - Real.cos α) := by
    rcases le_or_gt 0 (t - planarDerivFun θ) with hnonneg | hneg
    · simpa [d, abs_of_nonneg hnonneg] using hbound α
    · have hneg' := hbound (-α); rw [Real.sin_neg, Real.cos_neg] at hneg'
      simpa [d, abs_of_neg hneg] using
        (by linarith : -(t - planarDerivFun θ) * Real.sin α ≤ 5 * (1 - Real.cos α))
  have hmul : d * (1 + Real.cos α) * Real.sin α ≤ 5 * Real.sin α * Real.sin α := by
    calc d * (1 + Real.cos α) * Real.sin α = d * Real.sin α * (1 + Real.cos α) := by ring
      _ ≤ 5 * (1 - Real.cos α) * (1 + Real.cos α) :=
          mul_le_mul_of_nonneg_right habs_sin (by linarith)
      _ = 5 * Real.sin α * Real.sin α := by linear_combination -5 * Real.cos_sq_add_sin_sq α
  have hcancel : d * (1 + Real.cos α) ≤ 5 * Real.sin α := le_of_mul_le_mul_right hmul hsin_pos
  nlinarith

private lemma planarAsymBody_subset_closedBall :
    planarAsymBody ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (16 / 5) := by
  intro z hz; rw [mem_closedBall, dist_zero_right]
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; norm_num
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    obtain ⟨θ, hθ⟩ := exists_planarUnit_eq_of_mem_sphere (q := ‖z‖⁻¹ • z) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne'])
    have hle := (mem_planarAsymBody_iff.mp hz) θ
    rw [hθ, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show ‖z‖⁻¹ * ‖z‖ ^ 2 = ‖z‖ by field_simp] at hle
    exact hle.trans (planarSupportFun_bounds θ).2

private lemma mem_interior_planarAsymBody_of_forall_lt {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ θ : ℝ, ⟪planarUnit θ, w⟫ < planarSupportFun θ) :
    w ∈ interior planarAsymBody := by
  let g : ℝ → ℝ := fun θ ↦ planarSupportFun θ - ⟪planarUnit θ, w⟫
  have hg_cont : Continuous g := by
    simp only [g, planarSupportFun_apply, inner_planarUnit]; fun_prop
  obtain ⟨θ₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)⟩ hg_cont.continuousOn
  have hg_ge : ∀ θ : ℝ, g θ₀ ≤ g θ := fun θ ↦ by
    have h2pi : 0 < 2 * Real.pi := by positivity
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋; let θ' : ℝ := θ - k * (2 * Real.pi)
    have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by have := (le_div_iff₀ h2pi).mp (Int.floor_le (θ / (2 * Real.pi)))
          dsimp [θ', k]; linarith,
       by have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
          dsimp [θ', k]; linarith⟩
    have hu : planarUnit θ = planarUnit θ' := by
      rw [show θ = θ' + k * (2 * Real.pi) by dsimp [θ']; ring]
      ext i; fin_cases i <;>
        simp [planarUnit, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have hs : planarSupportFun θ = planarSupportFun θ' := by
      simp only [planarSupportFun_apply,
        show 3 * θ = 3 * θ' + ((3 * k : ℤ) : ℝ) * (2 * Real.pi) by dsimp [θ']; push_cast; ring,
        Real.cos_add_int_mul_two_pi]
    change g θ₀ ≤ planarSupportFun θ - ⟪planarUnit θ, w⟫
    rw [hu, hs]; exact hmin hθ'_mem
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨g θ₀, sub_pos.mpr (hw θ₀), fun z hz ↦ mem_planarAsymBody_iff.mpr fun θ ↦ ?_⟩
  have hstep : ⟪planarUnit θ, z - w⟫ < g θ₀ := (real_inner_le_norm _ _).trans_lt (by
    rw [norm_planarUnit, one_mul]; simpa [mem_ball, dist_eq_norm] using hz)
  have hge := hg_ge θ; dsimp [g] at hge
  linarith [show ⟪planarUnit θ, z⟫ = ⟪planarUnit θ, w⟫ + ⟪planarUnit θ, z - w⟫ by
    rw [← inner_add_right, add_sub_cancel]]

/-- The planar counterexample body `planarAsymBody` is a strictly convex body. -/
theorem isStrictlyConvexBody_planarAsymBody : IsStrictlyConvexBody planarAsymBody := by
  have hconv : Convex ℝ planarAsymBody := fun x hx y hy a b ha hb hab ↦
    mem_planarAsymBody_iff.mpr fun θ ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left (mem_planarAsymBody_iff.mp hx θ) ha,
        mul_le_mul_of_nonneg_left (mem_planarAsymBody_iff.mp hy θ) hb,
        show (a + b) * planarSupportFun θ = planarSupportFun θ by rw [hab, one_mul]]
  have hclosed : IsClosed planarAsymBody := by
    have hEq : planarAsymBody = ⋂ θ : ℝ, {z | ⟪planarUnit θ, z⟫ ≤ planarSupportFun θ} := by
      ext z; simp [mem_planarAsymBody_iff]
    rw [hEq]; exact isClosed_iInter fun θ ↦ isClosed_le (by fun_prop) continuous_const
  have hint : (interior planarAsymBody).Nonempty :=
    ⟨0, mem_interior_planarAsymBody_of_forall_lt fun θ ↦ by
      rw [inner_zero_right]; linarith [(planarSupportFun_bounds θ).1]⟩
  refine isStrictlyConvexBody_iff.mpr
    ⟨isConvexBody_iff.mpr ⟨hconv, Metric.isCompact_of_isClosed_isBounded hclosed
      (isBounded_closedBall.subset planarAsymBody_subset_closedBall), hint⟩, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  refine mem_interior_planarAsymBody_of_forall_lt fun θ ↦ ?_
  have hxθ := (mem_planarAsymBody_iff.mp hx) θ; have hyθ := (mem_planarAsymBody_iff.mp hy) θ
  refine lt_of_le_of_ne ((mem_planarAsymBody_iff.mp (hconv hx hy ha.le hb.le hab)) θ)
    fun hEq ↦ hxy ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hEq
  have hsum : a * (planarSupportFun θ - ⟪planarUnit θ, x⟫) +
      b * (planarSupportFun θ - ⟪planarUnit θ, y⟫) = 0 := by
    linear_combination -hEq + planarSupportFun θ * hab
  have hx_eq : ⟪planarUnit θ, x⟫ = planarSupportFun θ := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hxθ), mul_nonneg hb.le (sub_nonneg.mpr hyθ)]
  have hy_eq : ⟪planarUnit θ, y⟫ = planarSupportFun θ := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hxθ), mul_nonneg hb.le (sub_nonneg.mpr hyθ)]
  exact (eq_planarContactPt_of_mem_of_inner_eq hx hx_eq).trans
    (eq_planarContactPt_of_mem_of_inner_eq hy hy_eq).symm

/-! ### 3. Sphere embedding and Jordan–Brouwer enclosure of `planarOrthopticCurve` -/

private noncomputable def sqMap (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (z 0 ^ 2 - z 1 ^ 2) • EuclideanSpace.single 0 1 + (2 * z 0 * z 1) • EuclideanSpace.single 1 1

private lemma norm_sqMap (z : EuclideanSpace ℝ (Fin 2)) : ‖sqMap z‖ = ‖z‖ ^ 2 := by
  have hsq : ‖sqMap z‖ ^ 2 = (‖z‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sqMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      Real.norm_eq_abs, sq_abs]
    simp; ring
  nlinarith [norm_nonneg (sqMap z), sq_nonneg ‖z‖]

private lemma norm_sqMap_sub (z w : EuclideanSpace ℝ (Fin 2)) :
    ‖sqMap z - sqMap w‖ = ‖z - w‖ * ‖z + w‖ := by
  have hsq : ‖sqMap z - sqMap w‖ ^ 2 = (‖z - w‖ * ‖z + w‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sqMap, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Real.norm_eq_abs, sq_abs]
    simp; ring
  nlinarith [norm_nonneg (sqMap z - sqMap w),
    mul_nonneg (norm_nonneg (z - w)) (norm_nonneg (z + w))]

private noncomputable def clampBall (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (max 1 ‖z‖)⁻¹ • z

private lemma norm_clampBall_le_one (z : EuclideanSpace ℝ (Fin 2)) : ‖clampBall z‖ ≤ 1 := by
  have hpos : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)
  rw [clampBall, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (inv_mul_le_iff₀ hpos).mpr (by simp [le_max_right 1 ‖z‖])

private lemma norm_clampBall_sub_le (z w : EuclideanSpace ℝ (Fin 2)) :
    ‖clampBall z - clampBall w‖ ≤ 2 * ‖z - w‖ := by
  let rz := max 1 ‖z‖; let rw' := max 1 ‖w‖
  have hrz : 1 ≤ rz := le_max_left 1 ‖z‖; have hrw : 1 ≤ rw' := le_max_left 1 ‖w‖
  have hrz_pos : 0 < rz := by positivity
  have hrw_pos : 0 < rw' := by positivity
  rw [show clampBall z - clampBall w = rz⁻¹ • (z - w) + (rz⁻¹ - rw'⁻¹) • w by
    dsimp [clampBall, rz, rw']; module]
  have h1 : ‖rz⁻¹ • (z - w)‖ ≤ ‖z - w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrz_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hrz)
  have hdiff : |rw' - rz| ≤ ‖z - w‖ := by
    have habs : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le z w
    dsimp [rz, rw']
    rcases le_total 1 ‖z‖ with hz1 | hz1 <;> rcases le_total 1 ‖w‖ with hw1 | hw1
    · rwa [max_eq_right hw1, max_eq_right hz1]
    · rw [max_eq_left hw1, max_eq_right hz1]; rw [abs_le] at habs ⊢; constructor <;> linarith
    · rw [max_eq_right hw1, max_eq_left hz1]; rw [abs_le] at habs ⊢; constructor <;> linarith
    · rw [max_eq_left hw1, max_eq_left hz1]; simp [norm_nonneg]
  have h2 : ‖(rz⁻¹ - rw'⁻¹) • w‖ ≤ ‖z - w‖ := by
    rw [norm_smul, Real.norm_eq_abs, show rz⁻¹ - rw'⁻¹ = (rw' - rz) / (rz * rw') by field_simp,
      abs_div, abs_of_pos (mul_pos hrz_pos hrw_pos), div_mul_eq_mul_div]
    have hw_le : ‖w‖ ≤ rz * rw' := (le_max_right 1 ‖w‖).trans
      (le_mul_of_one_le_left hrw_pos.le hrz)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le (abs_nonneg _))
      (mul_pos hrz_pos hrw_pos).le).trans
        ((mul_div_cancel_right₀ _ (mul_pos hrz_pos hrw_pos).ne').trans_le hdiff)
  exact (norm_add_le _ _).trans (by linarith)

private noncomputable def orthopticPerturb (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := (1 / 5 : ℝ) • sqMap (sqMap (clampBall z))

private lemma norm_orthopticPerturb_sub_le (z w : EuclideanSpace ℝ (Fin 2)) :
    ‖orthopticPerturb z - orthopticPerturb w‖ ≤ (8 / 5 : ℝ) * ‖z - w‖ := by
  let a := clampBall z; let b := clampBall w
  have ha := norm_clampBall_le_one z; have hb := norm_clampBall_le_one w
  have hsa : ‖sqMap a‖ ≤ 1 := by rw [norm_sqMap]; nlinarith [norm_nonneg a]
  have hsb : ‖sqMap b‖ ≤ 1 := by rw [norm_sqMap]; nlinarith [norm_nonneg b]
  have h1 : ‖sqMap a - sqMap b‖ ≤ 2 * ‖a - b‖ := by
    rw [norm_sqMap_sub]
    nlinarith [norm_nonneg (a - b), show ‖a + b‖ ≤ 2 from (norm_add_le a b).trans (by linarith)]
  have h2 : ‖sqMap (sqMap a) - sqMap (sqMap b)‖ ≤ 4 * ‖a - b‖ := by
    rw [norm_sqMap_sub]
    nlinarith [norm_nonneg (sqMap a - sqMap b),
      show ‖sqMap a + sqMap b‖ ≤ 2 from (norm_add_le (sqMap a) (sqMap b)).trans (by linarith)]
  rw [orthopticPerturb, orthopticPerturb, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  linarith [norm_clampBall_sub_le z w]

private noncomputable def mainSimMap (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (3 * (z 0 - z 1)) • EuclideanSpace.single 0 1 + (3 * (z 0 + z 1)) • EuclideanSpace.single 1 1

private noncomputable def mainSimInv (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 6 : ℝ) * (w 0 + w 1)) • EuclideanSpace.single 0 1 +
    ((1 / 6 : ℝ) * (w 1 - w 0)) • EuclideanSpace.single 1 1

private noncomputable def orthopticGlobalMap (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := mainSimMap z + orthopticPerturb z

private lemma continuous_orthopticGlobalMap : Continuous orthopticGlobalMap := by
  have hmain : Continuous mainSimMap := by
    change Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦
      (3 * (z 0 - z 1)) • EuclideanSpace.single 0 1 +
        (3 * (z 0 + z 1)) • EuclideanSpace.single 1 1
    fun_prop
  have hpert : Continuous orthopticPerturb :=
    (LipschitzWith.of_dist_le_mul (K := (8 / 5 : NNReal)) fun z w ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat]
      exact norm_orthopticPerturb_sub_le z w).continuous
  exact hmain.add hpert

private lemma orthopticGlobalMap_planarUnit (θ : ℝ) :
    orthopticGlobalMap (planarUnit θ) = planarOrthopticPt θ := by
  have hclamp : clampBall (planarUnit θ) = planarUnit θ := by
    rw [clampBall, max_eq_left (norm_planarUnit θ).le, inv_one, one_smul]
  have hsq : ∀ φ : ℝ, sqMap (planarUnit φ) = planarUnit (2 * φ) := fun φ ↦ by
    ext i; fin_cases i
    · simp [sqMap, planarUnit, Real.cos_two_mul']
    · simp [sqMap, planarUnit, Real.sin_two_mul]; ring
  have h3sin : Real.cos (3 * (θ + Real.pi / 2)) = Real.sin (3 * θ) := by
    rw [show 3 * (θ + Real.pi / 2) = 3 * θ + Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
  rw [orthopticGlobalMap, orthopticPerturb, hclamp, hsq θ, hsq (2 * θ),
    show 2 * (2 * θ) = 3 * θ + θ by ring]
  ext i; fin_cases i <;>
    (simp [mainSimMap, planarOrthopticPt, planarSupportFun_apply, h3sin, planarUnit,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_add (3 * θ) θ,
      Real.sin_add (3 * θ) θ]; ring)

private lemma norm_orthopticGlobalMap_sub_ge (z w : EuclideanSpace ℝ (Fin 2)) :
    2 * ‖z - w‖ ≤ ‖orthopticGlobalMap z - orthopticGlobalMap w‖ := by
  have hsq : 18 * ‖z - w‖ ^ 2 = ‖mainSimMap z - mainSimMap w‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [mainSimMap, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Real.norm_eq_abs, sq_abs]
    simp; ring
  have h1 : 4 * ‖z - w‖ ≤ ‖mainSimMap z - mainSimMap w‖ := by
    nlinarith [sq_nonneg ‖z - w‖, norm_nonneg (z - w), norm_nonneg (mainSimMap z - mainSimMap w)]
  have htri : ‖mainSimMap z - mainSimMap w‖ ≤ ‖orthopticGlobalMap z - orthopticGlobalMap w‖ +
      ‖orthopticPerturb z - orthopticPerturb w‖ := by
    rw [show mainSimMap z - mainSimMap w = (orthopticGlobalMap z - orthopticGlobalMap w) -
      (orthopticPerturb z - orthopticPerturb w) by dsimp [orthopticGlobalMap]; module]
    exact norm_sub_le _ _
  linarith [norm_orthopticPerturb_sub_le z w, norm_nonneg (z - w)]

private lemma bijective_orthopticGlobalMap : Function.Bijective orthopticGlobalMap := by
  refine ⟨fun z w hEq ↦ ?_, fun y ↦ ?_⟩
  · have hle := norm_orthopticGlobalMap_sub_ge z w
    rw [hEq, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  · let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ mainSimInv (y - orthopticPerturb z)
    have hinv_le : ∀ a b : EuclideanSpace ℝ (Fin 2),
        ‖mainSimInv a - mainSimInv b‖ ≤ (1 / 4 : ℝ) * ‖a - b‖ := fun a b ↦ by
      have hsq : ‖mainSimInv a - mainSimInv b‖ ^ 2 = (1 / 18 : ℝ) * ‖a - b‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [mainSimInv, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, Real.norm_eq_abs, sq_abs]
        simp; ring
      nlinarith [sq_nonneg ‖a - b‖, norm_nonneg (mainSimInv a - mainSimInv b),
        norm_nonneg (a - b)]
    have hlip : LipschitzWith (2 / 5 : NNReal) F := LipschitzWith.of_dist_le_mul fun z w ↦ by
      rw [NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
      have h1 := hinv_le (y - orthopticPerturb z) (y - orthopticPerturb w)
      rw [show (y - orthopticPerturb z) - (y - orthopticPerturb w) =
        -(orthopticPerturb z - orthopticPerturb w) by module, norm_neg] at h1
      linarith [norm_orthopticPerturb_sub_le z w]
    obtain ⟨z, hz_fix, _, _⟩ :=
      ContractingWith.exists_fixedPoint ⟨by norm_num, hlip⟩ 0 (edist_ne_top 0 (F 0))
    have hminv : ∀ w : EuclideanSpace ℝ (Fin 2), mainSimMap (mainSimInv w) = w := fun w ↦ by
      ext i; fin_cases i <;> (simp [mainSimMap, mainSimInv]; ring)
    have hz_eq : y - orthopticPerturb z = mainSimMap z := by
      have h1 := congrArg mainSimMap hz_fix.eq; dsimp [F] at h1; rwa [hminv] at h1
    exact ⟨z, by rw [orthopticGlobalMap, ← hz_eq, sub_add_cancel]⟩

private noncomputable def orthopticHomeomorph :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  { toEquiv := Equiv.ofBijective orthopticGlobalMap bijective_orthopticGlobalMap
    continuous_toFun := continuous_orthopticGlobalMap
    continuous_invFun := Metric.continuous_iff.mpr fun y ε hε ↦ ⟨2 * ε, by positivity,
      fun y' hy' ↦ by
        let e := Equiv.ofBijective orthopticGlobalMap bijective_orthopticGlobalMap
        have hge := norm_orthopticGlobalMap_sub_ge (e.symm y') (e.symm y)
        have he1 : orthopticGlobalMap (e.symm y') = y' := e.apply_symm_apply y'
        have he2 : orthopticGlobalMap (e.symm y) = y := e.apply_symm_apply y
        rw [he1, he2] at hge; rw [dist_eq_norm] at hy'
        change ‖e.symm y' - e.symm y‖ < ε
        linarith⟩ }

private lemma image_sphere_orthopticHomeomorph :
    orthopticHomeomorph '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      planarOrthopticCurve := by
  ext x; simp only [Set.mem_image, mem_planarOrthopticCurve_iff]
  refine ⟨fun ⟨q, hq, hqx⟩ ↦ ?_, fun ⟨θ, hθ⟩ ↦ ?_⟩
  · obtain ⟨θ, rfl⟩ := exists_planarUnit_eq_of_mem_sphere hq
    exact ⟨θ, (orthopticGlobalMap_planarUnit θ).symm.trans hqx⟩
  · exact ⟨planarUnit θ, by rw [mem_sphere_zero_iff_norm, norm_planarUnit],
      (orthopticGlobalMap_planarUnit θ).trans hθ⟩

/-- The $\pi/2$-orthoptic curve `planarOrthopticCurve` is an embedded $1$-sphere in
$\mathbb{R}^2$. -/
theorem isEmbeddedSphereOfDim_planarOrthopticCurve :
    IsEmbeddedSphereOfDim 2 planarOrthopticCurve := by
  rw [← image_sphere_orthopticHomeomorph]
  exact (isEmbeddedSphereOfDim_sphere 0 zero_lt_one).image_homeomorph orthopticHomeomorph

/-- `planarAsymBody` lies strictly inside the Jordan–Brouwer interior of
`planarOrthopticCurve`. -/
theorem planarAsymBody_subset_enclosure_planarOrthopticCurve :
    planarAsymBody ⊆ TauCeti.filledHull planarOrthopticCurve \ planarOrthopticCurve := by
  let U := orthopticHomeomorph '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hU_bdd : Bornology.IsBounded U :=
    ((isCompact_closedBall 0 1).image orthopticHomeomorph.continuous).isBounded.subset
      (Set.image_mono Metric.ball_subset_closedBall)
  have hU_fr : frontier U ⊆ planarOrthopticCurve := by
    dsimp [U]
    rw [← orthopticHomeomorph.image_frontier, frontier_ball 0 one_ne_zero,
      image_sphere_orthopticHomeomorph]
  have h0_U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := ⟨0, mem_ball_self zero_lt_one, by
    change orthopticGlobalMap 0 = 0
    ext i; fin_cases i <;> simp [orthopticGlobalMap, mainSimMap, orthopticPerturb, sqMap,
      clampBall]⟩
  have h0_filled : (0 : EuclideanSpace ℝ (Fin 2)) ∈ TauCeti.filledHull planarOrthopticCurve :=
    (TauCeti.subset_filledHull_of_frontier_subset hU_bdd hU_fr) h0_U
  have hdisj : Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (16 / 5))
      planarOrthopticCurve := Set.disjoint_left.mpr fun z hz_ball hz_curve ↦ by
    obtain ⟨θ, hθ⟩ := mem_planarOrthopticCurve_iff.mp hz_curve
    have hle : ‖planarOrthopticPt θ‖ ≤ 16 / 5 := by
      rw [show planarOrthopticPt θ = z by rw [planarOrthopticPt, hθ]]
      simpa [mem_closedBall, dist_zero_right] using hz_ball
    have hsq : ‖planarOrthopticPt θ‖ ^ 2 =
        planarSupportFun θ ^ 2 + planarSupportFun (θ + Real.pi / 2) ^ 2 := by
      dsimp [planarOrthopticPt]
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_planarUnit, norm_planarUnit, mul_one,
        mul_one, real_inner_smul_left, real_inner_smul_right, inner_planarUnit_orth]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith [(planarSupportFun_bounds θ).1, (planarSupportFun_bounds (θ + Real.pi / 2)).1,
      norm_nonneg (planarOrthopticPt θ)]
  have hball_filled :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (16 / 5)).isPreconnected.subset_filledHull
      hdisj ⟨0, mem_closedBall_self (by norm_num), h0_filled⟩
  exact fun z hz ↦ ⟨hball_filled (planarAsymBody_subset_closedBall hz),
    Set.disjoint_left.mp hdisj (planarAsymBody_subset_closedBall hz)⟩

/-! ### 4. Support double-cones along `planarOrthopticCurve` and non-symmetry -/

private lemma solidDoubleCone_planarOrthopticPt (θ : ℝ) :
    solidDoubleCone planarAsymBody (planarOrthopticPt θ) =
      {z : EuclideanSpace ℝ (Fin 2) |
        0 ≤ ⟪planarUnit θ, z - planarOrthopticPt θ⟫ *
          ⟪planarUnit (θ + Real.pi / 2), z - planarOrthopticPt θ⟫} := by
  rw [solidDoubleCone_def]
  let x := planarOrthopticPt θ
  have hx0 : ⟪planarUnit θ, x⟫ = planarSupportFun θ := (inner_planarBasis θ _ _).1
  have hx1 : ⟪planarUnit (θ + Real.pi / 2), x⟫ = planarSupportFun (θ + Real.pi / 2) :=
    (inner_planarBasis θ _ _).2
  ext z; simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨fun ⟨w, hw, hzw⟩ ↦ ?_, fun hprod ↦ ?_⟩
  · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hzw
    have hsub : z - x = t • (w - x) := by
      rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]; dsimp [x]; module
    have hw0 : ⟪planarUnit θ, w - x⟫ ≤ 0 := by
      rw [inner_sub_right, hx0]; linarith [(mem_planarAsymBody_iff.mp hw) θ]
    have hw1 : ⟪planarUnit (θ + Real.pi / 2), w - x⟫ ≤ 0 := by
      rw [inner_sub_right, hx1]; linarith [(mem_planarAsymBody_iff.mp hw) (θ + Real.pi / 2)]
    change 0 ≤ ⟪planarUnit θ, z - x⟫ * ⟪planarUnit (θ + Real.pi / 2), z - x⟫
    rw [hsub, real_inner_smul_right, real_inner_smul_right]
    nlinarith [sq_nonneg t, mul_nonneg_of_nonpos_of_nonpos hw0 hw1]
  · let a := ⟪planarUnit θ, z - x⟫; let b := ⟪planarUnit (θ + Real.pi / 2), z - x⟫
    have hz_basis : z - x = a • planarUnit θ + b • planarUnit (θ + Real.pi / 2) :=
      eq_planarUnit_basis θ (z - x)
    let β₁ := planarSupportFun (θ + Real.pi / 2) - planarDerivFun θ
    let α₂ := planarSupportFun θ + planarDerivFun (θ + Real.pi / 2)
    have hβ₁_pos : 0 < β₁ := by
      linarith [(planarSupportFun_bounds (θ + Real.pi / 2)).1,
        (abs_le.mp (planarDerivFun_abs_le θ)).2]
    have hα₂_pos : 0 < α₂ := by
      linarith [(planarSupportFun_bounds θ).1,
        (abs_le.mp (planarDerivFun_abs_le (θ + Real.pi / 2))).1]
    have hk₁_sub : planarContactPt θ - x = (-β₁) • planarUnit (θ + Real.pi / 2) := by
      dsimp [planarContactPt, x, planarOrthopticPt, β₁]; module
    have hk₂_sub : planarContactPt (θ + Real.pi / 2) - x = (-α₂) • planarUnit θ := by
      dsimp [planarContactPt, x, planarOrthopticPt, α₂]
      rw [show θ + Real.pi / 2 + Real.pi / 2 = θ + Real.pi by ring, planarUnit_add_pi]; module
    by_cases ha0 : a = 0
    · refine ⟨planarContactPt θ, planarContactPt_mem θ,
        mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-b / β₁, ?_⟩⟩
      change (-b / β₁) • (planarContactPt θ - x) + x = z
      rw [hk₁_sub, smul_smul, show (-b / β₁) * -β₁ = b by field_simp]
      have h := hz_basis; rw [ha0, zero_smul, zero_add] at h; rw [← h, sub_add_cancel]
    · by_cases hb0 : b = 0
      · refine ⟨planarContactPt (θ + Real.pi / 2), planarContactPt_mem (θ + Real.pi / 2),
          mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-a / α₂, ?_⟩⟩
        change (-a / α₂) • (planarContactPt (θ + Real.pi / 2) - x) + x = z
        rw [hk₂_sub, smul_smul, show (-a / α₂) * -α₂ = a by field_simp]
        have h := hz_basis; rw [hb0, zero_smul, add_zero] at h; rw [← h, sub_add_cancel]
      · have hab_pos : 0 < a * b := lt_of_le_of_ne hprod (mul_ne_zero ha0 hb0).symm
        let D := |a| / α₂ + |b| / β₁
        have hD_pos : 0 < D :=
          add_pos (div_pos (abs_pos.mpr ha0) hα₂_pos) (div_pos (abs_pos.mpr hb0) hβ₁_pos)
        let lam := (|a| / α₂) / D
        have h1_lam : 1 - lam = (|b| / β₁) / D := by dsimp [lam, D]; field_simp; ring
        let w := lam • planarContactPt (θ + Real.pi / 2) + (1 - lam) • planarContactPt θ
        have hw_mem : w ∈ planarAsymBody :=
          isStrictlyConvexBody_planarAsymBody.isConvexBody.convex
            (planarContactPt_mem (θ + Real.pi / 2)) (planarContactPt_mem θ)
            (by positivity) (by rw [h1_lam]; positivity) (add_sub_cancel lam 1)
        have hw_sub : w - x = (-|a| / D) • planarUnit θ +
            (-|b| / D) • planarUnit (θ + Real.pi / 2) := by
          rw [show w - x = lam • (planarContactPt (θ + Real.pi / 2) - x) +
            (1 - lam) • (planarContactPt θ - x) by dsimp [w]; module,
            hk₂_sub, hk₁_sub, h1_lam, smul_smul, smul_smul]
          dsimp [lam]
          rw [show |a| / α₂ / D * -α₂ = -|a| / D by field_simp,
            show |b| / β₁ / D * -β₁ = -|b| / D by field_simp]
        have hfin : ∀ s : ℝ, s * (-|a| / D) = a → s * (-|b| / D) = b →
            AffineMap.lineMap x w s = z := fun s hsa hsb ↦ by
          change s • (w - x) + x = z
          rw [hw_sub, smul_add, smul_smul, smul_smul, hsa, hsb, ← hz_basis, sub_add_cancel]
        rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
        · have hb_neg : b < 0 := by nlinarith
          exact ⟨w, hw_mem, mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨D, hfin D
            (by rw [abs_of_neg ha_neg]; field_simp) (by rw [abs_of_neg hb_neg]; field_simp)⟩⟩
        · have hb_pos : 0 < b := by nlinarith
          exact ⟨w, hw_mem, mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-D, hfin (-D)
            (by rw [abs_of_pos ha_pos]; field_simp) (by rw [abs_of_pos hb_pos]; field_simp)⟩⟩

private lemma frontier_quadrantCone :
    frontier {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 * z 1} =
      {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0 ∨ z 1 = 0} := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 * z 1
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hcl : closure {z | 0 ≤ f z} = {z | 0 ≤ f z} :=
    (isClosed_le continuous_const hf_cont).closure_eq
  ext z; rw [frontier, Set.mem_sdiff, hcl]
  refine ⟨fun ⟨hz_ge, hz_not_int⟩ ↦ ?_, fun hzero ↦ ?_⟩
  · have hnot_pos : ¬ (0 < f z) := fun hpos ↦
      hz_not_int (interior_maximal (t := {w | 0 < f w})
        (fun _ hw ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hw)))
        (isOpen_lt continuous_const hf_cont) hpos)
    exact mul_eq_zero.mp (le_antisymm (not_lt.mp hnot_pos) hz_ge)
  · refine ⟨by rcases hzero with h0 | h0 <;> simp [f, h0], fun hz_int ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
    let δ : ℝ := ε / 4; have hδ : 0 < δ := by positivity
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hmem : ∀ {u : EuclideanSpace ℝ (Fin 2)} {s : ℝ}, |s| = δ → ‖u‖ = 1 →
        z + s • u ∈ ball z ε := fun {u s} hs hu ↦ by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs, hu,
        mul_one]
      dsimp [δ]; linarith
    rcases eq_or_ne (z 1) 0 with hz1 | hz1
    · rcases eq_or_ne (z 0) 0 with hz0 | hz0
      · have hge : 0 ≤ f (z + δ • e₀ - δ • e₁) := hball (by
          rw [mem_ball, dist_eq_norm, show z + δ • e₀ - δ • e₁ - z = δ • e₀ - δ • e₁ by module]
          exact (norm_sub_le _ _).trans_lt (by
            simp [e₀, e₁, norm_smul, abs_of_pos hδ]; dsimp [δ]; linarith))
        have hf_val : f (z + δ • e₀ - δ • e₁) = -(δ ^ 2) := by
          dsimp [f]; simp [e₀, e₁, hz0, hz1]; ring
        nlinarith [sq_pos_of_pos hδ]
      · have hstep : ∀ s : ℝ, |s| = δ → 0 ≤ z 0 * s := fun s hs ↦ by
          have hge : 0 ≤ f (z + s • e₁) := hball (hmem hs (by simp [e₁]))
          dsimp [f] at hge; simpa [e₁, hz1] using hge
        rcases lt_or_gt_of_ne hz0 with hz0_neg | hz0_pos
        · nlinarith [hstep δ (abs_of_pos hδ)]
        · nlinarith [hstep (-δ) (by rw [abs_neg, abs_of_pos hδ])]
    · have hz0 : z 0 = 0 := hzero.resolve_right hz1
      have hstep : ∀ s : ℝ, |s| = δ → 0 ≤ s * z 1 := fun s hs ↦ by
        have hge : 0 ≤ f (z + s • e₀) := hball (hmem hs (by simp [e₀]))
        dsimp [f] at hge; simpa [e₀, hz0] using hge
      rcases lt_or_gt_of_ne hz1 with hz1_neg | hz1_pos
      · nlinarith [hstep δ (abs_of_pos hδ)]
      · nlinarith [hstep (-δ) (by rw [abs_neg, abs_of_pos hδ])]

private noncomputable def frameIsometryEquiv (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  let eLI : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ z 0 • planarUnit θ + z 1 • planarUnit (θ + Real.pi / 2)
      invFun := fun w ↦
        ⟪planarUnit θ, w⟫ • EuclideanSpace.single 0 1 +
          ⟪planarUnit (θ + Real.pi / 2), w⟫ • EuclideanSpace.single 1 1
      map_add' := fun z w ↦ by simp [add_smul]; module
      map_smul' := fun r z ↦ by simp [mul_smul, smul_add]
      left_inv := fun z ↦ by
        have ⟨h0, h1⟩ := inner_planarBasis θ (z 0) (z 1)
        ext i; fin_cases i <;> simp [-planarUnit_apply, h0, h1]
      right_inv := fun w ↦ by
        let v : EuclideanSpace ℝ (Fin 2) :=
          ⟪planarUnit θ, w⟫ • EuclideanSpace.single 0 1 +
            ⟪planarUnit (θ + Real.pi / 2), w⟫ • EuclideanSpace.single 1 1
        have hv0 : v 0 = ⟪planarUnit θ, w⟫ := by simp [v]
        have hv1 : v 1 = ⟪planarUnit (θ + Real.pi / 2), w⟫ := by simp [v]
        change v 0 • planarUnit θ + v 1 • planarUnit (θ + Real.pi / 2) = w
        rw [hv0, hv1]; exact (eq_planarUnit_basis θ w).symm
      norm_map' := fun z ↦ by
        have hsq : ‖z 0 • planarUnit θ + z 1 • planarUnit (θ + Real.pi / 2)‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, norm_planarUnit, norm_planarUnit,
            real_inner_smul_left, real_inner_smul_right, inner_planarUnit_orth,
            EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        change ‖z 0 • planarUnit θ + z 1 • planarUnit (θ + Real.pi / 2)‖ = ‖z‖
        nlinarith [norm_nonneg (z 0 • planarUnit θ + z 1 • planarUnit (θ + Real.pi / 2)),
          norm_nonneg z] }
  eLI.toIsometryEquiv.trans (IsometryEquiv.vaddConst (planarOrthopticPt θ))

private lemma frameIsometryEquiv_apply (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    frameIsometryEquiv θ z =
      planarOrthopticPt θ + (z 0 • planarUnit θ + z 1 • planarUnit (θ + Real.pi / 2)) := by
  dsimp [frameIsometryEquiv]
  rw [IsometryEquiv.vaddConst_apply, vadd_eq_add, add_comm]

private lemma image_frameIsometryEquiv_set (θ : ℝ) (P : ℝ → ℝ → Prop) :
    frameIsometryEquiv θ '' {z : EuclideanSpace ℝ (Fin 2) | P (z 0) (z 1)} =
      {w : EuclideanSpace ℝ (Fin 2) |
        P ⟪planarUnit θ, w - planarOrthopticPt θ⟫
          ⟪planarUnit (θ + Real.pi / 2), w - planarOrthopticPt θ⟫} := by
  ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun hw ↦ ?_⟩
  · have hw_sub : w - planarOrthopticPt θ =
        z 0 • planarUnit θ + z 1 • planarUnit (θ + Real.pi / 2) := by
      rw [← hzw, frameIsometryEquiv_apply, add_sub_cancel_left]
    have ⟨h0, h1⟩ := inner_planarBasis θ (z 0) (z 1)
    rwa [hw_sub, h0, h1]
  · let z : EuclideanSpace ℝ (Fin 2) :=
      ⟪planarUnit θ, w - planarOrthopticPt θ⟫ • EuclideanSpace.single 0 1 +
        ⟪planarUnit (θ + Real.pi / 2), w - planarOrthopticPt θ⟫ • EuclideanSpace.single 1 1
    have hz0 : z 0 = ⟪planarUnit θ, w - planarOrthopticPt θ⟫ := by simp [z]
    have hz1 : z 1 = ⟪planarUnit (θ + Real.pi / 2), w - planarOrthopticPt θ⟫ := by simp [z]
    refine ⟨z, by rwa [hz0, hz1], ?_⟩
    rw [frameIsometryEquiv_apply, hz0, hz1, ← eq_planarUnit_basis θ (w - planarOrthopticPt θ),
      add_sub_cancel]

private lemma image_axes_frameIsometryEquiv (θ : ℝ) :
    frameIsometryEquiv θ '' {z : EuclideanSpace ℝ (Fin 2) | z 0 = 0 ∨ z 1 = 0} =
      supportDoubleCone planarAsymBody (planarOrthopticPt θ) := by
  rw [supportDoubleCone_def, ← frontier_quadrantCone,
    ← IsometryEquiv.coe_toHomeomorph (frameIsometryEquiv θ),
    (frameIsometryEquiv θ).toHomeomorph.image_frontier, IsometryEquiv.coe_toHomeomorph,
    image_frameIsometryEquiv_set θ (fun a b ↦ 0 ≤ a * b), solidDoubleCone_planarOrthopticPt θ]

private lemma supportDoubleCone_planarOrthopticPt (θ : ℝ) :
    supportDoubleCone planarAsymBody (planarOrthopticPt θ) =
      {w : EuclideanSpace ℝ (Fin 2) |
        ⟪planarUnit θ, w - planarOrthopticPt θ⟫ = 0 ∨
          ⟪planarUnit (θ + Real.pi / 2), w - planarOrthopticPt θ⟫ = 0} := by
  rw [← image_axes_frameIsometryEquiv θ]
  exact image_frameIsometryEquiv_set θ (fun a b ↦ a = 0 ∨ b = 0)

/-- `planarAsymBody` is not centrally symmetric. -/
theorem not_isCentrallySymmetric_planarAsymBody : ¬ IsCentrallySymmetric planarAsymBody := by
  rw [← exists_isSymmetricAbout_iff]
  rintro ⟨c, hc⟩
  have hc_forall := isSymmetricAbout_iff_forall.mp hc
  have hcenter_eq : ∀ θ : ℝ, ⟪planarUnit θ, c⟫ = (1 / 5 : ℝ) * Real.cos (3 * θ) := fun θ ↦ by
    have hle1 := (mem_planarAsymBody_iff.mp
      (hc_forall _ (planarContactPt_mem (θ + Real.pi)))) θ
    have hle2 := (mem_planarAsymBody_iff.mp
      (hc_forall _ (planarContactPt_mem θ))) (θ + Real.pi)
    have hk_pi : ⟪planarUnit θ, planarContactPt (θ + Real.pi)⟫ =
        -planarSupportFun (θ + Real.pi) := by
      have hself := inner_planarContactPt_self (θ + Real.pi)
      rw [planarUnit_add_pi, inner_neg_left] at hself; linarith
    have htwo : (2 : ℕ) • c = (2 : ℝ) • c := by rw [two_smul, two_smul]
    rw [htwo, inner_sub_right, real_inner_smul_right, hk_pi] at hle1
    rw [htwo, planarUnit_add_pi, inner_neg_left, inner_sub_right, real_inner_smul_right,
      inner_planarContactPt_self] at hle2
    have hdiff : planarSupportFun θ - planarSupportFun (θ + Real.pi) =
        (2 / 5 : ℝ) * Real.cos (3 * θ) := by
      simp only [planarSupportFun_apply, show 3 * (θ + Real.pi) = 3 * θ + 2 * Real.pi + Real.pi
        by ring, Real.cos_add_pi, Real.cos_add_two_pi]; ring
    linarith
  have hc0 : c 0 = 1 / 5 := by
    have h0 := hcenter_eq 0
    rw [inner_planarUnit, Real.cos_zero, Real.sin_zero, mul_zero, Real.cos_zero] at h0; linarith
  have hc1 : c 1 = 0 := by
    have hpi2 := hcenter_eq (Real.pi / 2)
    rw [inner_planarUnit, Real.cos_pi_div_two, Real.sin_pi_div_two,
      show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero] at hpi2; linarith
  have hpi3 := hcenter_eq (Real.pi / 3)
  rw [inner_planarUnit, hc0, hc1, Real.cos_pi_div_three, mul_zero, add_zero,
    show 3 * (Real.pi / 3) = Real.pi by ring, Real.cos_pi] at hpi3
  norm_num at hpi3

/-- **Remark 2 (`conos_simetricos.tex:278`)**: in dimension $n = 2$, `planarAsymBody` lies in the
Jordan–Brouwer interior of the embedded $1$-sphere `planarOrthopticCurve`, every point of
`planarOrthopticCurve` has a distinct partner on `planarOrthopticCurve` whose support double-cone
is a nonzero translate, and all support double-cones along `planarOrthopticCurve` are pairwise
congruent via ambient Euclidean rigid motions, yet `planarAsymBody` is not centrally symmetric. -/
theorem remark_two_planar_orthoptic_counterexample :
    IsStrictlyConvexBody planarAsymBody ∧
      (IsEmbeddedSphereOfDim 2 planarOrthopticCurve ∧
        planarAsymBody ⊆ TauCeti.filledHull planarOrthopticCurve \ planarOrthopticCurve) ∧
      ((∀ x ∈ planarOrthopticCurve, ∃ y ∈ planarOrthopticCurve,
          ∃ p : EuclideanSpace ℝ (Fin 2),
            y ≠ x ∧ p ≠ 0 ∧
            supportDoubleCone planarAsymBody y = p +ᵥ supportDoubleCone planarAsymBody x) ∧
        (∀ x₁ ∈ planarOrthopticCurve, ∀ x₂ ∈ planarOrthopticCurve,
          ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2),
            e '' supportDoubleCone planarAsymBody x₁ =
              supportDoubleCone planarAsymBody x₂)) ∧
      (¬ IsCentrallySymmetric planarAsymBody ∧
        ¬ AreConcentricSymmetric planarAsymBody planarOrthopticCurve) := by
  refine ⟨isStrictlyConvexBody_planarAsymBody,
    ⟨isEmbeddedSphereOfDim_planarOrthopticCurve,
      planarAsymBody_subset_enclosure_planarOrthopticCurve⟩,
    ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩,
    ⟨not_isCentrallySymmetric_planarAsymBody,
      fun hconc ↦ not_isCentrallySymmetric_planarAsymBody hconc.isCentrallySymmetric_left⟩⟩
  · obtain ⟨θ, hx_eq⟩ := mem_planarOrthopticCurve_iff.mp hx
    rw [show x = planarOrthopticPt θ by rw [← hx_eq, planarOrthopticPt]]
    let y := planarOrthopticPt (θ + Real.pi / 2)
    have hy_ne : y ≠ planarOrthopticPt θ := fun hEq ↦ by
      have h1 : ⟪planarUnit θ, planarOrthopticPt θ⟫ = planarSupportFun θ :=
        (inner_planarBasis θ _ _).1
      have h2 : ⟪planarUnit θ, y⟫ = -planarSupportFun (θ + Real.pi) := by
        dsimp [y, planarOrthopticPt]
        rw [show θ + Real.pi / 2 + Real.pi / 2 = θ + Real.pi by ring, planarUnit_add_pi,
          inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_planarUnit_orth, inner_neg_right, inner_planarUnit_self]; ring
      rw [hEq] at h2
      linarith [(planarSupportFun_bounds θ).1, (planarSupportFun_bounds (θ + Real.pi)).1]
    refine ⟨y, mem_planarOrthopticCurve_iff.mpr
        ⟨θ + Real.pi / 2, by dsimp [y]; rw [planarOrthopticPt]⟩,
      y - planarOrthopticPt θ, hy_ne, sub_ne_zero.mpr hy_ne, ?_⟩
    rw [supportDoubleCone_planarOrthopticPt (θ + Real.pi / 2),
      supportDoubleCone_planarOrthopticPt θ]
    ext z
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_ofPred_eq,
      show -(y - planarOrthopticPt θ) + z - planarOrthopticPt θ = z - y by module,
      show θ + Real.pi / 2 + Real.pi / 2 = θ + Real.pi by ring, planarUnit_add_pi,
      inner_neg_left, neg_eq_zero]
    exact or_comm
  · obtain ⟨θ₁, hθ₁⟩ := mem_planarOrthopticCurve_iff.mp hx₁
    obtain ⟨θ₂, hθ₂⟩ := mem_planarOrthopticCurve_iff.mp hx₂
    rw [show x₁ = planarOrthopticPt θ₁ by rw [← hθ₁, planarOrthopticPt],
      show x₂ = planarOrthopticPt θ₂ by rw [← hθ₂, planarOrthopticPt]]
    refine ⟨(frameIsometryEquiv θ₁).symm.trans (frameIsometryEquiv θ₂), ?_⟩
    change (frameIsometryEquiv θ₂ ∘ (frameIsometryEquiv θ₁).symm) ''
      supportDoubleCone planarAsymBody (planarOrthopticPt θ₁) =
      supportDoubleCone planarAsymBody (planarOrthopticPt θ₂)
    rw [Set.image_comp, ← image_axes_frameIsometryEquiv θ₁, ← image_axes_frameIsometryEquiv θ₂]
    congr 1; ext z; simp

/-! ### 5. Non-smooth, non-ellipsoid 3D symmetric lens witness (`3 ≤ n`) -/

/-- Symmetric three-dimensional lens formed by intersecting the two closed balls of radius $2$
centered at $(0, 0, \pm 1)$ in $\mathbb{R}^3$. -/
noncomputable def lensBody3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall (EuclideanSpace.single 2 1) 2 ∩
    Metric.closedBall (-EuclideanSpace.single 2 1) 2

theorem lensBody3D_def :
    lensBody3D =
      Metric.closedBall (EuclideanSpace.single 2 1) 2 ∩
        Metric.closedBall (-EuclideanSpace.single 2 1) 2 := by
  rw [lensBody3D]

@[simp, grind =]
theorem mem_lensBody3D_iff {z : EuclideanSpace ℝ (Fin 3)} :
    z ∈ lensBody3D ↔
      z ∈ Metric.closedBall (EuclideanSpace.single 2 1) 2 ∧
        z ∈ Metric.closedBall (-EuclideanSpace.single 2 1) 2 := by
  rw [lensBody3D, Set.mem_inter_iff]

/-- **Intended-domain 3D non-smooth witness**: the three-dimensional lens `lensBody3D` and
`Metric.sphere 0 3` jointly satisfy all hypotheses (and conclusion) of Theorem 1 on a
non-smooth, non-ellipsoid strictly convex body in $\mathbb{R}^3$. -/
theorem joint_nonvacuous_nonSmooth_lens_3d :
    IsStrictlyConvexBody lensBody3D ∧
      (IsEmbeddedSphereOfDim 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3) ∧
        lensBody3D ⊆
          TauCeti.filledHull (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3) \
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
        ∃ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3,
          ∃ p : EuclideanSpace ℝ (Fin 3),
            y ≠ x ∧ p ≠ 0 ∧
            supportDoubleCone lensBody3D y = p +ᵥ supportDoubleCone lensBody3D x) ∧
      AreConcentricSymmetric lensBody3D (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3) := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hb₁ := isStrictlyConvexBody_closedBall e₂ (by norm_num : (0 : ℝ) < 2)
  have hb₂ := isStrictlyConvexBody_closedBall (-e₂) (by norm_num : (0 : ℝ) < 2)
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
  have h0_int : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior lensBody3D := by
    rw [lensBody3D_def, interior_inter]
    refine ⟨ball_subset_interior_closedBall ?_, ball_subset_interior_closedBall ?_⟩ <;>
      simp [mem_ball, dist_eq_norm]
  have hstrict : IsStrictlyConvexBody lensBody3D := by
    refine isStrictlyConvexBody_iff.mpr
      ⟨isConvexBody_iff.mpr ⟨hb₁.isConvexBody.convex.inter hb₂.isConvexBody.convex,
        hb₁.isConvexBody.isCompact.inter_right isClosed_closedBall, ⟨0, h0_int⟩⟩, ?_⟩
    intro x hx y hy hxy a b ha hb hab; rw [lensBody3D_def, interior_inter]
    exact ⟨hb₁.strictConvex hx.1 hy.1 hxy ha hb hab, hb₂.strictConvex hx.2 hy.2 hxy ha hb hab⟩
  have hencl : lensBody3D ⊆
      TauCeti.filledHull (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3) \
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3 := by
    rw [enclosure_sphere 0 (by norm_num : (0 : ℝ) < 3)]; intro z hz
    rw [mem_lensBody3D_iff, mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm,
      sub_neg_eq_add] at hz
    have hpara : ‖z + e₂‖ ^ 2 + ‖z - e₂‖ ^ 2 = 2 * ‖z‖ ^ 2 + 2 * ‖e₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    rw [he₂_norm] at hpara; rw [mem_ball, dist_zero_right]
    nlinarith [hz.1, hz.2, norm_nonneg (z - e₂), norm_nonneg (z + e₂), norm_nonneg z]
  have hneg_lens : -lensBody3D = lensBody3D := by
    ext z; simp only [Set.mem_neg, mem_lensBody3D_iff, mem_closedBall, dist_eq_norm]
    rw [show ‖-z - e₂‖ = ‖z - -e₂‖ by rw [← norm_neg]; congr 1; module,
      show ‖-z - -e₂‖ = ‖z - e₂‖ by rw [← norm_neg]; congr 1; module]
    exact and_comm
  have hneg_sphere : -Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3 =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 3 := by ext x; simp
  refine ⟨hstrict, ⟨isEmbeddedSphereOfDim_sphere 0 (by norm_num), hencl⟩,
    fun x hx ↦ ?_,
    areConcentricSymmetric_iff.mpr ⟨0, isSymmetricAbout_zero_iff.mpr hneg_lens,
      isSymmetricAbout_zero_iff.mpr hneg_sphere⟩⟩
  have hx_norm : ‖x‖ = 3 := mem_sphere_zero_iff_norm.mp hx
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; norm_num at hx_norm
  refine ⟨-x, by simp [hx_norm], (-2 : ℝ) • x,
    fun hEq ↦ hx_ne ((smul_eq_zero.mp (show (2 : ℝ) • x = 0 by
      calc (2 : ℝ) • x = x - -x := by module
        _ = 0 := by rw [hEq, sub_self])).resolve_left (by norm_num)),
    smul_ne_zero (by norm_num) hx_ne, ?_⟩
  let τ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    Homeomorph.vaddConst ((-2 : ℝ) • x)
  have hτ_image : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), τ '' S = ((-2 : ℝ) • x) +ᵥ S :=
    fun S ↦ by
      ext z; simp only [Set.mem_image, Set.mem_vadd_set_iff_neg_vadd_mem, τ,
        Homeomorph.vaddConst_apply, vadd_eq_add]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ by convert hy using 1; rw [← hyz]; module,
        fun hz ↦ ⟨z + (2 : ℝ) • x, by convert hz using 1; module, by module⟩⟩
  have hsolid : τ '' solidDoubleCone lensBody3D x = solidDoubleCone lensBody3D (-x) := by
    rw [solidDoubleCone_def, solidDoubleCone_def]
    ext z; simp only [Set.mem_image, τ, Homeomorph.vaddConst_apply, vadd_eq_add, Set.mem_iUnion,
      exists_prop, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq,
      AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    refine ⟨fun ⟨y, ⟨w, hw, t, ht⟩, hyz⟩ ↦
        ⟨-w, hneg_lens ▸ Set.neg_mem_neg.mpr hw, -t, by rw [← hyz, ← ht]; module⟩,
      fun ⟨w, hw, t, ht⟩ ↦
        ⟨z + (2 : ℝ) • x, ⟨-w, hneg_lens ▸ Set.neg_mem_neg.mpr hw, -t, by rw [← ht]; module⟩,
          by module⟩⟩
  rw [supportDoubleCone_def, supportDoubleCone_def]
  have hfr := (τ.image_frontier (solidDoubleCone lensBody3D x)).symm
  rwa [hsolid, hτ_image] at hfr

end Papers.arxiv_2108_01732
