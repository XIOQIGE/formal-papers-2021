module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Limitations on Realistic
   Hyperbolic Graph Drawing", arXiv:2108.07441, https://arxiv.org/abs/2108.07441. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07441.HyperbolicDisks

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle.Convex

/-!
# Hyperbolic Triangle Incircles (Lemma 6)

This module proves the hyperbolic ray distance law and Lemma 6 (`lem:inradius`, existence and
`ln √3` upper bound for the inscribed circle of a finite hyperbolic triangle) from Section 3 of
David Eppstein's *"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`):

* **Hyperbolic ray distance law**: `sinh_infDist_geodesicLine_ray`,
  `infDist_geodesicLine_ray_strictMono`, and
  `sinh_infDist_geodesicLine_le_exp_of_mem_geodesicSegment`.
* **Lemma 6 (`lem:inradius`, `main.tex:171-174`)**: `incircle_feet`,
  `inradius_lt_log_sqrt_three`, and `lemma_inradius`.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

/-! ### 1. Exact Hyperbolic Ray Distance Law -/

/-- Exact sine law for the hyperbolic distance from a point on a geodesic ray starting on a
geodesic line `g`: if `B ∈ range (geodesicLine g)` and `I ≠ B`, then for every `s : ℝ`,
`sinh (infDist (geodesicLine (geodesicBetween B I) s) (range (geodesicLine g))) * sinh (dist B I) =
  |sinh s| * sinh (infDist I (range (geodesicLine g)))`. -/
theorem sinh_infDist_geodesicLine_ray {g : PSL(2, ℝ)} {B I : ℍ}
    (hB : B ∈ Set.range (geodesicLine g)) (_hBI : B ≠ I) (s : ℝ) :
    Real.sinh (Metric.infDist (geodesicLine (geodesicBetween B I) s) (Set.range (geodesicLine g))) *
        Real.sinh (dist B I) =
      |Real.sinh s| * Real.sinh (Metric.infDist I (Set.range (geodesicLine g))) := by
  rcases hB with ⟨tB, htB⟩
  -- Normalize `g ↦ 1` and `B ↦ UpperHalfPlane.I` via `k := (g * dilation tB)⁻¹`!
  set k : PSL(2, ℝ) := (g * ↑(Matrix.SpecialLinearGroup.dilation tB))⁻¹
  have hk_range : k • Set.range (geodesicLine g) = Set.range (geodesicLine 1) := by
    rw [smul_range_geodesicLine]
    have hmul : k * g = ↑(Matrix.SpecialLinearGroup.dilation (-tB)) := by
      simp only [k, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
        ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    rw [hmul, ← one_mul (↑(Matrix.SpecialLinearGroup.dilation (-tB)) : PSL(2, ℝ))]
    ext z
    simp only [Set.mem_range, geodesicLine_mul_dilation]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨-tB + t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t + tB, by simpa using ht⟩⟩
  have hkB : k • B = UpperHalfPlane.I := by
    rw [← htB, smul_geodesicLine]
    have hmul : k * g = ↑(Matrix.SpecialLinearGroup.dilation (-tB)) := by
      simp only [k, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one,
        ← QuotientGroup.mk_inv, Matrix.SpecialLinearGroup.dilation_inv]
    rw [hmul, ← one_mul (↑(Matrix.SpecialLinearGroup.dilation (-tB)) : PSL(2, ℝ)),
      geodesicLine_mul_dilation, neg_add_cancel, geodesicLine_zero, one_smul]
  have hhI : (k * geodesicBetween B I) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, show geodesicBetween B I • UpperHalfPlane.I = B by
      simpa [geodesicLine_zero] using geodesicLine_geodesicBetween_zero B I, hkB]
  -- Lift `h = k * geodesicBetween B I` to `A : SL(2, ℝ)` with `A • I = I`
  generalize h_eq : k * geodesicBetween B I = h at hhI
  induction h using QuotientGroup.induction_on with | H A => ?_
  have hAI : A • UpperHalfPlane.I = UpperHalfPlane.I := by
    simpa [UpperHalfPlane.pslMk_smul] using hhI
  obtain ⟨h11, h10⟩ := (Matrix.SpecialLinearGroup.smul_I_eq_I_iff A).mp hAI
  have hsq := Matrix.SpecialLinearGroup.sq_add_sq_eq_one_of_smul_I_eq_I hAI
  set a : ℝ := A 0 0
  set b : ℝ := A 0 1
  -- Direct coordinate formula: `sinh (infDist (A • geodesicLine 1 t) (range (geodesicLine 1))) = 2
  -- * |a * b| * |sinh t|`
  have hformula : ∀ t : ℝ,
      Real.sinh (Metric.infDist (geodesicLine (A : PSL(2, ℝ)) t) (Set.range (geodesicLine 1))) =
        2 * |a * b| * |Real.sinh t| := by
    intro t
    rw [infDist_range_geodesicLine_one, sinh_dist_foot_one]
    set z : ℍ := geodesicLine (A : PSL(2, ℝ)) t
    have hz_eq : z = A • geodesicLine 1 t := by
      dsimp only [z]
      rw [← UpperHalfPlane.pslMk_smul, smul_geodesicLine, mul_one]
    have hz_coe : (z : ℂ) = ((a : ℂ) * (⟨0, Real.exp t⟩ : ℂ) + b) /
        ((-(b : ℝ) : ℂ) * (⟨0, Real.exp t⟩ : ℂ) + a) := by
      rw [hz_eq, UpperHalfPlane.specialLinearGroup_apply]
      simp [geodesicLine_one_apply, h11, h10, a, b]
    have hden_pos : 0 < a ^ 2 + b ^ 2 * Real.exp t ^ 2 := by
      have hexp : 0 < Real.exp t ^ 2 := by positivity
      by_cases hb0 : b = 0
      · rw [hb0] at hsq ⊢; nlinarith
      · positivity
    have hden_ns : Complex.normSq ((-(b : ℝ) : ℂ) * (⟨0, Real.exp t⟩ : ℂ) + a) =
        a ^ 2 + b ^ 2 * Real.exp t ^ 2 := by
      simp [Complex.normSq_apply]
      ring
    have hz_re : z.re = a * b * (1 - Real.exp t ^ 2) / (a ^ 2 + b ^ 2 * Real.exp t ^ 2) := by
      have h1 := congrArg Complex.re hz_coe
      rw [Complex.div_re, hden_ns] at h1
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re, Complex.neg_im, mul_zero, sub_zero, zero_mul,
        add_zero, zero_add, UpperHalfPlane.coe_re] at h1
      rw [h1]; field_simp [hden_pos.ne']; ring
    have hz_im : z.im = Real.exp t / (a ^ 2 + b ^ 2 * Real.exp t ^ 2) := by
      have h1 := congrArg Complex.im hz_coe
      rw [Complex.div_im, hden_ns] at h1
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re, Complex.neg_im, mul_zero, sub_zero, zero_mul,
        add_zero, zero_add, UpperHalfPlane.coe_im] at h1
      rw [h1, ← sub_div]
      congr 1
      linear_combination Real.exp t * hsq
    rw [hz_re, hz_im, abs_div, abs_of_pos hden_pos, div_div_div_cancel_right₀ hden_pos.ne',
      abs_mul]
    have hsh_eq : |1 - Real.exp t ^ 2| / Real.exp t = 2 * |Real.sinh t| := by
      have h1 : |1 - Real.exp t ^ 2| / Real.exp t = |(Real.exp t ^ 2 - 1) / Real.exp t| := by
        rw [abs_div, abs_of_pos (Real.exp_pos t), abs_sub_comm]
      rw [h1, Real.sinh_eq, abs_div _ (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ two_ne_zero]
      congr 1
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos t).ne']
    rw [mul_div_assoc, hsh_eq]
    ring
  have h1 : Metric.infDist (geodesicLine (geodesicBetween B I) s) (Set.range (geodesicLine g)) =
      Metric.infDist (geodesicLine (A : PSL(2, ℝ)) s) (Set.range (geodesicLine 1)) := by
    rw [← hk_range, ← infDist_smul_set k, smul_geodesicLine, h_eq]
  have h2 : Metric.infDist I (Set.range (geodesicLine g)) =
      Metric.infDist (geodesicLine (A : PSL(2, ℝ)) (dist B I)) (Set.range (geodesicLine 1)) := by
    conv_lhs => arg 1; rw [← geodesicLine_geodesicBetween_dist B I]
    rw [← hk_range, ← infDist_smul_set k, smul_geodesicLine, h_eq]
  rw [h1, h2, hformula s, hformula (dist B I), abs_of_nonneg (Real.sinh_nonneg_iff.mpr dist_nonneg)]
  ring

/-- Moving outward along a geodesic ray starting at `B ∈ range (geodesicLine g)` through
`I ∉ range (geodesicLine g)` strictly increases the hyperbolic distance to `range (geodesicLine g)`.
-/
theorem infDist_geodesicLine_ray_strictMono {g : PSL(2, ℝ)} {B I : ℍ}
    (hB : B ∈ Set.range (geodesicLine g)) (hI : I ∉ Set.range (geodesicLine g))
    {s : ℝ} (hs : dist B I < s) :
    Metric.infDist I (Set.range (geodesicLine g)) <
      Metric.infDist (geodesicLine (geodesicBetween B I) s) (Set.range (geodesicLine g)) := by
  have hBI : B ≠ I := fun heq ↦ hI (heq ▸ hB)
  have hd_pos : 0 < dist B I := dist_pos.mpr hBI
  have hs_pos : 0 < s := hd_pos.trans hs
  have hinf_pos : 0 < Metric.infDist I (Set.range (geodesicLine g)) := by
    have hclosed : IsClosed (Set.range (geodesicLine g)) :=
      (isometry_geodesicLine g).isClosedEmbedding.isClosed_range
    exact (hclosed.notMem_iff_infDist_pos ⟨B, hB⟩).mp hI
  have hlaw := sinh_infDist_geodesicLine_ray hB hBI s
  rw [abs_of_pos (Real.sinh_pos_iff.mpr hs_pos)] at hlaw
  have hsh_lt : Real.sinh (dist B I) < Real.sinh s := Real.sinh_strictMono hs
  have hsh_inf_pos : 0 < Real.sinh (Metric.infDist I (Set.range (geodesicLine g))) :=
    Real.sinh_pos_iff.mpr hinf_pos
  have hsh_d_pos : 0 < Real.sinh (dist B I) := Real.sinh_pos_iff.mpr hd_pos
  have hsh_gt : Real.sinh (Metric.infDist I (Set.range (geodesicLine g))) <
      Real.sinh (Metric.infDist (geodesicLine (geodesicBetween B I) s)
        (Set.range (geodesicLine g))) := by
    nlinarith
  exact Real.sinh_strictMono.lt_iff_lt.mp hsh_gt

/-- Exponential decay along a geodesic segment from `B ∈ range (geodesicLine g)` to `I`: for any
`p ∈ geodesicSegment B I`,
`sinh (infDist p (range (geodesicLine g))) ≤ exp (-dist p I) * sinh (infDist I (range ...))`. -/
theorem sinh_infDist_geodesicLine_le_exp_of_mem_geodesicSegment {g : PSL(2, ℝ)} {B I p : ℍ}
    (hB : B ∈ Set.range (geodesicLine g)) (hp : p ∈ geodesicSegment B I) :
    Real.sinh (Metric.infDist p (Set.range (geodesicLine g))) ≤
      Real.exp (-dist p I) * Real.sinh (Metric.infDist I (Set.range (geodesicLine g))) := by
  rcases eq_or_ne B I with rfl | hBI
  · rw [geodesicSegment_self, Set.mem_singleton_iff] at hp
    subst hp
    simp
  rw [mem_geodesicSegment_iff] at hp
  rcases hp with ⟨s, ⟨hs0, hsd⟩, rfl⟩
  have hd_pos : 0 < dist B I := dist_pos.mpr hBI
  have hdist_pI : dist (geodesicLine (geodesicBetween B I) s) I = dist B I - s := by
    have hI_eq : I = geodesicLine (geodesicBetween B I) (dist B I) :=
      (geodesicLine_geodesicBetween_dist B I).symm
    conv_lhs => arg 2; rw [hI_eq]
    rw [dist_geodesicLine, abs_of_nonpos (sub_nonpos.mpr hsd), neg_sub]
  rw [hdist_pI]
  have hlaw := sinh_infDist_geodesicLine_ray hB hBI s
  rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hs0)] at hlaw
  have hsh_d_pos : 0 < Real.sinh (dist B I) := Real.sinh_pos_iff.mpr hd_pos
  -- Show `sinh s / sinh d ≤ exp (-(d - s))`, i.e., `sinh s ≤ exp (s - d) * sinh d`!
  have hratio : Real.sinh s ≤ Real.exp (-(dist B I - s)) * Real.sinh (dist B I) := by
    rw [Real.sinh_eq, Real.sinh_eq]
    have hmul : Real.exp (-(dist B I - s)) * Real.exp (dist B I) = Real.exp s := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul2 : Real.exp (-(dist B I - s)) * Real.exp (-dist B I) =
        Real.exp (s - 2 * dist B I) := by
      rw [← Real.exp_add]; congr 1; ring
    have hle : Real.exp (s - 2 * dist B I) ≤ Real.exp (-s) :=
      Real.exp_le_exp.mpr (by linarith)
    nlinarith
  have hinf_nonneg : 0 ≤ Real.sinh (Metric.infDist I (Set.range (geodesicLine g))) :=
    Real.sinh_nonneg_iff.mpr Metric.infDist_nonneg
  nlinarith

/-! ### 2. Lemma 6 (`lem:inradius`): Existence and Upper Bound `ln √3` -/

/-- For `z ≠ UpperHalfPlane.I`, the velocity at `I` toward `z` has nonnegative real part iff
`0 ≤ z.re`. -/
private theorem velocity_re_nonneg_iff_re_nonneg {z : ℍ} (hz : z ≠ UpperHalfPlane.I) :
    0 ≤ (velocity (geodesicBetween UpperHalfPlane.I z) 0).re ↔ 0 ≤ z.re := by
  by_cases hre : z.re = 0
  · have hgb : (velocity (geodesicBetween UpperHalfPlane.I z) 0).re = 0 := by
      have hz_mem : z ∈ Set.range (geodesicLine (1 : PSL(2, ℝ))) :=
        (mem_range_geodesicLine_iff 1 z).mpr (by simpa using hre)
      rcases hz_mem with ⟨t, rfl⟩
      have ht0 : t ≠ 0 := fun h0 ↦ hz (by simp [h0, geodesicLine_zero])
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have hgb' : geodesicBetween UpperHalfPlane.I (geodesicLine 1 t) = TauCeti.pslS := by
          symm
          refine eq_geodesicBetween_of_geodesicLine_eq hz.symm ?_ ?_
          · rw [← one_mul TauCeti.pslS, geodesicLine_mul_pslS, neg_zero, geodesicLine_zero,
              one_smul]
          · rw [← one_mul TauCeti.pslS, geodesicLine_mul_pslS,
              show UpperHalfPlane.I = geodesicLine 1 0 by simp [geodesicLine_zero],
              dist_geodesicLine, zero_sub, abs_neg, abs_of_neg hneg, neg_neg]
        rw [hgb', ← one_mul TauCeti.pslS, velocity_mul_pslS, velocity_one]; simp
      · rw [geodesicBetween_I_geodesicLine_one hpos, velocity_one]; simp
    simp [hre, hgb]
  · have hre_I : UpperHalfPlane.I.re ≠ z.re := by simpa [UpperHalfPlane.I_re] using Ne.symm hre
    obtain ⟨μ, hμ, hv⟩ := exists_velocity_geodesicBetween_zero_eq hre_I
    rw [UpperHalfPlane.I_re, sub_zero] at hμ
    have hvre : (velocity (geodesicBetween UpperHalfPlane.I z) 0).re = -μ := by
      rw [hv, UpperHalfPlane.coe_I]
      simp [Complex.mul_re]
    rw [hvre]
    constructor
    · intro hneg_μ
      by_contra hlt; push Not at hlt
      nlinarith
    · intro hz_nonneg
      have hz_pos : 0 < z.re := lt_of_le_of_ne hz_nonneg (Ne.symm hre)
      nlinarith

/-- Pure complex-plane fact: if three unit complex numbers `u₁, u₂, u₃` do not all lie in any
closed half-plane `{w : 0 ≤ (w * exp (-φ * I)).re}`, then their pairwise angles sum to `2 * π`. -/
private theorem sum_angle_eq_two_pi_of_not_in_halfPlane {u₁ u₂ u₃ : ℂ}
    (h1 : ‖u₁‖ = 1) (h2 : ‖u₂‖ = 1) (h3 : ‖u₃‖ = 1)
    (hno : ∀ φ : ℝ, ¬ (0 ≤ (u₁ * Complex.exp (-(φ : ℂ) * Complex.I)).re ∧
      0 ≤ (u₂ * Complex.exp (-(φ : ℂ) * Complex.I)).re ∧
      0 ≤ (u₃ * Complex.exp (-(φ : ℂ) * Complex.I)).re)) :
    InnerProductGeometry.angle u₁ u₂ + InnerProductGeometry.angle u₂ u₃ +
      InnerProductGeometry.angle u₃ u₁ = 2 * π := by
  have hunit : ∀ w : ℂ, ‖w‖ = 1 → w = Complex.exp ((w.arg : ℂ) * Complex.I) := fun w hw ↦ by
    simpa [hw] using (Complex.norm_mul_exp_arg_mul_I w).symm
  have hre_rot : ∀ (w : ℂ) (φ : ℝ), ‖w‖ = 1 →
      (w * Complex.exp (-(φ : ℂ) * Complex.I)).re = Real.cos (w.arg - φ) := by
    intro w φ hw
    conv_lhs => rw [hunit w hw]
    rw [← Complex.exp_add]
    have hexp : (w.arg : ℂ) * Complex.I + -(φ : ℂ) * Complex.I =
        ((w.arg - φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  have hangle_exp : ∀ (a b : ℝ), a ≤ b → b - a ≤ π →
      InnerProductGeometry.angle (Complex.exp ((a : ℂ) * Complex.I))
        (Complex.exp ((b : ℂ) * Complex.I)) = b - a := by
    intro a b hab hpi
    have hnorm : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := fun x ↦
      Complex.norm_exp_ofReal_mul_I x
    rw [InnerProductGeometry.angle, hnorm a, hnorm b, mul_one, div_one, Complex.inner]
    have hre : (Complex.exp ((b : ℂ) * Complex.I) *
        starRingEnd ℂ (Complex.exp ((a : ℂ) * Complex.I))).re = Real.cos (b - a) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      have : (b : ℂ) * Complex.I + (a : ℂ) * -Complex.I = ((b - a : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    rw [hre, Real.arccos_cos (sub_nonneg.mpr hab) hpi]
  -- WLOG assume `u₁.arg ≤ u₂.arg ≤ u₃.arg` (the goal and hypotheses are symmetric under
  -- permutations!)
  suffices hsorted : ∀ (v₁ v₂ v₃ : ℂ), ‖v₁‖ = 1 → ‖v₂‖ = 1 → ‖v₃‖ = 1 →
      v₁.arg ≤ v₂.arg → v₂.arg ≤ v₃.arg →
      (∀ φ : ℝ, ¬ (0 ≤ Real.cos (v₁.arg - φ) ∧ 0 ≤ Real.cos (v₂.arg - φ) ∧
        0 ≤ Real.cos (v₃.arg - φ))) →
      InnerProductGeometry.angle v₁ v₂ + InnerProductGeometry.angle v₂ v₃ +
        InnerProductGeometry.angle v₃ v₁ = 2 * π by
    have hno' : ∀ φ : ℝ, ¬ (0 ≤ Real.cos (u₁.arg - φ) ∧ 0 ≤ Real.cos (u₂.arg - φ) ∧
        0 ≤ Real.cos (u₃.arg - φ)) := fun φ ↦ by
      simpa only [hre_rot u₁ φ h1, hre_rot u₂ φ h2, hre_rot u₃ φ h3] using hno φ
    rcases le_total u₁.arg u₂.arg with h12 | h21 <;>
      rcases le_total u₂.arg u₃.arg with h23 | h32 <;>
      rcases le_total u₁.arg u₃.arg with h13 | h31
    · exact hsorted u₁ u₂ u₃ h1 h2 h3 h12 h23 hno'
    · exact hsorted u₁ u₂ u₃ h1 h2 h3 h12 h23 hno'
    · have := hsorted u₁ u₃ u₂ h1 h3 h2 h13 h32 (fun φ ⟨a, c, b⟩ ↦ hno' φ ⟨a, b, c⟩)
      rw [InnerProductGeometry.angle_comm u₁ u₃, InnerProductGeometry.angle_comm u₃ u₂,
        InnerProductGeometry.angle_comm u₂ u₁] at this; linarith
    · have := hsorted u₃ u₁ u₂ h3 h1 h2 h31 h12 (fun φ ⟨c, a, b⟩ ↦ hno' φ ⟨a, b, c⟩)
      linarith
    · have := hsorted u₂ u₁ u₃ h2 h1 h3 h21 h13 (fun φ ⟨b, a, c⟩ ↦ hno' φ ⟨a, b, c⟩)
      rw [InnerProductGeometry.angle_comm u₂ u₁, InnerProductGeometry.angle_comm u₁ u₃,
        InnerProductGeometry.angle_comm u₃ u₂] at this; linarith
    · have := hsorted u₂ u₃ u₁ h2 h3 h1 h23 h31 (fun φ ⟨b, c, a⟩ ↦ hno' φ ⟨a, b, c⟩)
      linarith
    · have := hsorted u₃ u₂ u₁ h3 h2 h1 h32 h21 (fun φ ⟨c, b, a⟩ ↦ hno' φ ⟨a, b, c⟩)
      rw [InnerProductGeometry.angle_comm u₃ u₂, InnerProductGeometry.angle_comm u₂ u₁,
        InnerProductGeometry.angle_comm u₁ u₃] at this; linarith
    · have := hsorted u₃ u₂ u₁ h3 h2 h1 h32 h21 (fun φ ⟨c, b, a⟩ ↦ hno' φ ⟨a, b, c⟩)
      rw [InnerProductGeometry.angle_comm u₃ u₂, InnerProductGeometry.angle_comm u₂ u₁,
        InnerProductGeometry.angle_comm u₁ u₃] at this; linarith
  intro v₁ v₂ v₃ hv1 hv2 hv3 h12 h23 hno_cos
  set a := v₁.arg
  set b := v₂.arg
  set c := v₃.arg
  have ha_lo : -π < a := Complex.neg_pi_lt_arg v₁
  have hc_hi : c ≤ π := Complex.arg_le_pi v₃
  -- All three cyclic gaps `b - a`, `c - b`, `2π + a - c` must be `≤ π`!
  have hd1 : b - a ≤ π := by
    by_contra hgt; push Not at hgt
    apply hno_cos ((b + a + 2 * π) / 2)
    refine ⟨?_, ?_, ?_⟩
    · rw [← Real.cos_add_two_pi (a - (b + a + 2 * π) / 2)]
      apply Real.cos_nonneg_of_mem_Icc
      exact ⟨by linarith, by linarith⟩
    · apply Real.cos_nonneg_of_mem_Icc; exact ⟨by linarith, by linarith⟩
    · apply Real.cos_nonneg_of_mem_Icc; exact ⟨by linarith, by linarith⟩
  have hd2 : c - b ≤ π := by
    by_contra hgt; push Not at hgt
    apply hno_cos ((c + b + 2 * π) / 2)
    refine ⟨?_, ?_, ?_⟩
    · rw [← Real.cos_add_two_pi]
      apply Real.cos_nonneg_of_mem_Icc; exact ⟨by linarith, by linarith⟩
    · rw [← Real.cos_add_two_pi]
      apply Real.cos_nonneg_of_mem_Icc; exact ⟨by linarith, by linarith⟩
    · apply Real.cos_nonneg_of_mem_Icc; exact ⟨by linarith, by linarith⟩
  have hd3 : 2 * π + a - c ≤ π := by
    by_contra hgt; push Not at hgt
    apply hno_cos ((a + c) / 2)
    refine ⟨?_, ?_, ?_⟩
    · apply Real.cos_nonneg_of_mem_Icc; exact ⟨by linarith, by linarith⟩
    · apply Real.cos_nonneg_of_mem_Icc; exact ⟨by linarith, by linarith⟩
    · apply Real.cos_nonneg_of_mem_Icc; exact ⟨by linarith, by linarith⟩
  have h12_eq : InnerProductGeometry.angle v₁ v₂ = b - a := by
    conv_lhs => rw [hunit v₁ hv1, hunit v₂ hv2]
    exact hangle_exp a b h12 hd1
  have h23_eq : InnerProductGeometry.angle v₂ v₃ = c - b := by
    conv_lhs => rw [hunit v₂ hv2, hunit v₃ hv3]
    exact hangle_exp b c h23 hd2
  have h31_eq : InnerProductGeometry.angle v₃ v₁ = 2 * π + a - c := by
    have hper : Complex.exp ((a : ℂ) * Complex.I) =
        Complex.exp (((a + 2 * π : ℝ) : ℂ) * Complex.I) := by
      have : ((a + 2 * π : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I + 2 * π * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    conv_lhs => rw [hunit v₃ hv3, hunit v₁ hv1, hper]
    have hca : c ≤ a + 2 * π := by linarith
    have hsub : a + 2 * π - c ≤ π := by linarith
    have := hangle_exp c (a + 2 * π) hca hsub
    linarith
  linarith

/-- No vertex of a non-collinear triangle lies on the boundary of an inscribed circle (otherwise
both adjacent sides would meet `I X` perpendicularly at `X`, forcing collinearity). -/
private theorem incircle_dist_vertex_ne {X Y Z I : ℍ} {r : ℝ}
    (hnc' : NonCollinearH X Y Z) (hinc' : IsIncircle X Y Z I r) : dist I X ≠ r := by
  intro hIX
  have hfoot_X : ∀ {U V W : ℍ}, NonCollinearH U V W → IsIncircle U V W I r → dist I U = r →
      interiorAngle U I V = π / 2 := by
    intro U V W hncU hincU hIU
    set g := geodesicBetween U V
    obtain ⟨t₀, hinf_eq, _, hperp⟩ := exists_foot_geodesicLine g I
    have hdist0 : dist I (geodesicLine g t₀) = r := by
      have hle : dist I (geodesicLine g t₀) ≤ r := by
        rw [← hinf_eq, ← hincU.dist_ab]
        exact Metric.infDist_le_infDist_of_subset
          (geodesicSegment_subset_range_geodesicLine U V) ⟨U, left_mem_geodesicSegment U V⟩
      have hmem0 : geodesicLine g t₀ ∈ geodesicSegment U V := by
        rw [← triangle_inter_range_geodesicLine hncU.ne_ab hncU.notMem_range]
        exact ⟨hincU.subset_triangle (Metric.mem_closedBall.mpr
          (by rw [dist_comm]; exact hle)), ⟨t₀, rfl⟩⟩
      have hge : r ≤ dist I (geodesicLine g t₀) := by
        rw [← hincU.dist_ab]; exact Metric.infDist_le_dist_of_mem hmem0
      exact le_antisymm hle hge
    have hI_off : I ∉ Set.range (geodesicLine g) := by
      intro hmem
      have : dist I (geodesicLine g t₀) = 0 := by rw [← hinf_eq, Metric.infDist_zero_of_mem hmem]
      linarith [hincU.radius_pos]
    have hU_foot : geodesicLine g t₀ = U := by
      by_contra hne
      have h90 := hperp hI_off 0 (fun heq ↦
        hne (by rw [← heq, geodesicLine_geodesicBetween_zero]))
      rw [geodesicLine_geodesicBetween_zero] at h90
      have hnc_IUF : NonCollinearH I U (geodesicLine g t₀) := by
        have h1 : NonCollinearH (geodesicLine g t₀) U I := by
          refine nonCollinearH_mk hne fun hmem ↦ hI_off ?_
          have heq := range_geodesicLine_eq_of_mem hne
            (mem_range_geodesicLine_geodesicBetween_left _ _)
            (mem_range_geodesicLine_geodesicBetween_right _ _)
            ⟨t₀, rfl⟩ ⟨0, geodesicLine_geodesicBetween_zero U V⟩
          rwa [← heq]
        exact h1.rotate.swap_left
      have hpyth := cosh_hypotenuse_right_triangle (isRightTriangleH_mk hnc_IUF h90)
      rw [hIU, dist_comm (geodesicLine g t₀) I, hdist0] at hpyth
      have hgt1 : 1 < Real.cosh (dist (geodesicLine g t₀) U) :=
        Real.one_lt_cosh.mpr (dist_pos.mpr hne).ne'
      nlinarith [Real.cosh_pos r]
    have ht0_ne : dist U V ≠ t₀ := fun heq ↦ hncU.ne_ab (by
      rw [← hU_foot, ← heq, geodesicLine_geodesicBetween_dist])
    have h := hperp hI_off (dist U V) ht0_ne
    rwa [hU_foot, geodesicLine_geodesicBetween_dist] at h
  have h90_Y : interiorAngle X I Y = π / 2 := hfoot_X hnc' hinc' hIX
  have hinc_XZ : IsIncircle X Z Y I r :=
    { radius_pos := hinc'.radius_pos
      subset_triangle := by
        have htri : triangle X Z Y = triangle X Y Z := by
          rw [triangle_swap_left, triangle_rotate, triangle_rotate]
        rw [htri]; exact hinc'.subset_triangle
      dist_ab := by rw [geodesicSegment_comm]; exact hinc'.dist_ca
      dist_bc := by rw [geodesicSegment_comm]; exact hinc'.dist_bc
      dist_ca := by rw [geodesicSegment_comm]; exact hinc'.dist_ab }
  have hnc_XZ : NonCollinearH X Z Y := hnc'.rotate.swap_left.rotate.rotate
  have h90_Z : interiorAngle X I Z = π / 2 := hfoot_X hnc_XZ hinc_XZ hIX
  have hXI : X ≠ I := fun heq ↦ by
    rw [heq, dist_self] at hIX; linarith [hinc'.radius_pos]
  set k : PSL(2, ℝ) := (geodesicBetween X I)⁻¹
  have hkX : k • X = UpperHalfPlane.I := inv_geodesicBetween_smul_left X I
  have hkI : k • I = geodesicLine 1 (dist X I) := inv_geodesicBetween_smul_right X I
  have h90_Y' : interiorAngle UpperHalfPlane.I (geodesicLine 1 (dist X I)) (k • Y) = π / 2 := by
    rw [← hkX, ← hkI, interiorAngle_smul k hXI hnc'.ne_ab]; exact h90_Y
  have h90_Z' : interiorAngle UpperHalfPlane.I (geodesicLine 1 (dist X I)) (k • Z) = π / 2 := by
    rw [← hkX, ← hkI, interiorAngle_smul k hXI hnc'.ne_ac]; exact h90_Z
  have hnorm1 : ∀ w : ℍ, UpperHalfPlane.I ≠ w →
      interiorAngle UpperHalfPlane.I (geodesicLine 1 (dist X I)) w = π / 2 →
      Complex.normSq (w : ℂ) = 1 := by
    intro w hIw hang
    have hnc_w : NonCollinearH UpperHalfPlane.I (geodesicLine 1 (dist X I)) w := by
      refine nonCollinearH_mk (fun heq ↦ (dist_pos.mpr hXI).ne' (geodesicLine_injective 1
        (by simpa [geodesicLine_zero] using heq.symm))) fun hmem ↦ ?_
      rw [geodesicBetween_I_geodesicLine_one (dist_pos.mpr hXI)] at hmem
      rcases hmem with ⟨s, rfl⟩
      have hs0 : s ≠ 0 := fun h0 ↦ hIw (by simp [h0, geodesicLine_zero])
      rcases lt_or_gt_of_ne hs0 with hneg | hpos
      · have : interiorAngle UpperHalfPlane.I (geodesicLine 1 (dist X I))
            (geodesicLine 1 s) = π := by
          have hgb : geodesicBetween UpperHalfPlane.I (geodesicLine 1 s) = TauCeti.pslS := by
            symm; refine eq_geodesicBetween_of_geodesicLine_eq hIw ?_ ?_
            · rw [← one_mul TauCeti.pslS, geodesicLine_mul_pslS, neg_zero, geodesicLine_zero,
                one_smul]
            · rw [← one_mul TauCeti.pslS, geodesicLine_mul_pslS,
                show UpperHalfPlane.I = geodesicLine 1 0 by simp [geodesicLine_zero],
                dist_geodesicLine, zero_sub, abs_neg, abs_of_neg hneg, neg_neg]
          rw [interiorAngle_def, geodesicBetween_I_geodesicLine_one (dist_pos.mpr hXI), hgb,
            geodesicAngle_comm, ← one_mul TauCeti.pslS, geodesicAngle_mul_pslS_left,
            geodesicAngle_self, sub_zero]
        linarith [Real.pi_pos]
      · have : interiorAngle UpperHalfPlane.I (geodesicLine 1 (dist X I))
            (geodesicLine 1 s) = 0 := by
          rw [interiorAngle_def, geodesicBetween_I_geodesicLine_one (dist_pos.mpr hXI),
            geodesicBetween_I_geodesicLine_one hpos, geodesicAngle_self]
        linarith [Real.pi_pos]
    have hlaw := cosh_dist_law_of_cosines hnc_w
    rw [hang, Real.cos_pi_div_two, mul_zero, sub_zero] at hlaw
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at hlaw
    simp only [geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
      UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_sub, sub_zero, neg_sq, zero_pow two_ne_zero,
      zero_add, one_pow, mul_one] at hlaw
    have hd_pos : 0 < dist X I := dist_pos.mpr hXI
    have hne_exp : Real.exp (dist X I) ^ 2 - 1 ≠ 0 := by
      have : 1 < Real.exp (dist X I) := Real.one_lt_exp_iff.mpr hd_pos
      nlinarith
    have hns : Complex.normSq (w : ℂ) = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.normSq_apply, coe_re, coe_im]; ring
    rw [hns]
    field_simp [w.im_pos.ne', (Real.exp_pos (dist X I)).ne'] at hlaw
    have hfac : (Real.exp (dist X I) ^ 2 - 1) * (w.re ^ 2 + w.im ^ 2 - 1) = 0 := by
      linear_combination -hlaw
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd h0 hne_exp
    · linarith
  have hkY_ns := hnorm1 (k • Y)
    (fun heq ↦ hnc'.ne_ab (MulAction.injective k (hkX.trans heq))) h90_Y'
  have hkZ_ns := hnorm1 (k • Z)
    (fun heq ↦ hnc'.ne_ac (MulAction.injective k (hkX.trans heq))) h90_Z'
  have hon_rot4 : ∀ w : ℍ, Complex.normSq (w : ℂ) = 1 →
      w ∈ Set.range
        (geodesicLine (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ))) := by
    intro w hns
    rw [mem_range_geodesicLine_iff_sideForm_eq_zero, sideForm_mk]
    have h00 : (Matrix.SpecialLinearGroup.rotation (π / 4) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        Real.cos (π / 4) := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
    have h01 : (Matrix.SpecialLinearGroup.rotation (π / 4) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        Real.sin (π / 4) := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
    have h10 : (Matrix.SpecialLinearGroup.rotation (π / 4) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
        -Real.sin (π / 4) := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
    have h11 : (Matrix.SpecialLinearGroup.rotation (π / 4) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        Real.cos (π / 4) := by rw [Matrix.SpecialLinearGroup.coe_rotation]; simp
    rw [h00, h01, h10, h11, Real.sin_pi_div_four, Real.cos_pi_div_four, hns]
    ring
  have hI_on : UpperHalfPlane.I ∈ Set.range
      (geodesicLine (↑(Matrix.SpecialLinearGroup.rotation (π / 4)) : PSL(2, ℝ))) :=
    hon_rot4 UpperHalfPlane.I (by simp)
  have hY_on := hon_rot4 (k • Y) hkY_ns
  have hZ_on := hon_rot4 (k • Z) hkZ_ns
  have hne_IY : UpperHalfPlane.I ≠ k • Y :=
    fun heq ↦ hnc'.ne_ab (MulAction.injective k (hkX.trans heq))
  have heq_line := range_geodesicLine_eq_of_mem hne_IY
    (mem_range_geodesicLine_geodesicBetween_left _ _)
    (mem_range_geodesicLine_geodesicBetween_right _ _) hI_on hY_on
  have hkZ_in : k • Z ∈ Set.range (geodesicLine (geodesicBetween (k • X) (k • Y))) := by
    rw [hkX, heq_line]; exact hZ_on
  rw [geodesicBetween_smul k hnc'.ne_ab, ← smul_range_geodesicLine] at hkZ_in
  rcases hkZ_in with ⟨u, hu, heq⟩
  exact hnc'.notMem_range ((MulAction.injective k heq) ▸ hu)

/-- For any inscribed circle `IsIncircle A B C I r` of a non-collinear triangle `A B C`, the
incenter `I` is at distance `r` from all three full geodesic lines `AB`, `BC`, `CA`, and its
orthogonal feet lie strictly inside the open sides, giving six hyperbolic right triangles. -/
theorem incircle_feet {A B C I : ℍ} {r : ℝ} (hnc : NonCollinearH A B C)
    (hinc : IsIncircle A B C I r) :
    ∃ Fc Fa Fb : ℍ,
      Fc ∈ openGeodesicSegment A B ∧
      Fa ∈ openGeodesicSegment B C ∧
      Fb ∈ openGeodesicSegment C A ∧
      dist I Fc = r ∧ dist I Fa = r ∧ dist I Fb = r ∧
      IsRightTriangleH I A Fc ∧ IsRightTriangleH I B Fc ∧
      IsRightTriangleH I B Fa ∧ IsRightTriangleH I C Fa ∧
      IsRightTriangleH I C Fb ∧ IsRightTriangleH I A Fb := by
  have hside : ∀ {X Y Z : ℍ}, NonCollinearH X Y Z → IsIncircle X Y Z I r →
      ∃ F ∈ openGeodesicSegment X Y, dist I F = r ∧
        IsRightTriangleH I X F ∧ IsRightTriangleH I Y F := by
    intro X Y Z hnc' hinc'
    set g := geodesicBetween X Y
    obtain ⟨t₀, hinf_eq, _, hperp⟩ := exists_foot_geodesicLine g I
    set F := geodesicLine g t₀
    have hdist_IF : dist I F = r := by
      have hle : dist I F ≤ r := by
        rw [← hinf_eq, ← hinc'.dist_ab]
        exact Metric.infDist_le_infDist_of_subset
          (geodesicSegment_subset_range_geodesicLine X Y) ⟨X, left_mem_geodesicSegment X Y⟩
      have hF_in_tri : F ∈ triangle X Y Z :=
        hinc'.subset_triangle (Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hle))
      have hF_seg : F ∈ geodesicSegment X Y := by
        rw [← triangle_inter_range_geodesicLine hnc'.ne_ab hnc'.notMem_range]
        exact ⟨hF_in_tri, ⟨t₀, rfl⟩⟩
      have hge : r ≤ dist I F := by
        rw [← hinc'.dist_ab]; exact Metric.infDist_le_dist_of_mem hF_seg
      exact le_antisymm hle hge
    have hF_seg : F ∈ geodesicSegment X Y := by
      rw [← triangle_inter_range_geodesicLine hnc'.ne_ab hnc'.notMem_range]
      exact ⟨hinc'.subset_triangle (Metric.mem_closedBall.mpr (by rw [dist_comm, hdist_IF])),
        ⟨t₀, rfl⟩⟩
    have hI_off : I ∉ Set.range (geodesicLine g) := by
      intro hmem
      have h0 : dist I F = 0 := by
        rw [← hinf_eq, Metric.infDist_zero_of_mem hmem]
      linarith [hinc'.radius_pos]
    have hF_ne_X : F ≠ X := fun hFX ↦ incircle_dist_vertex_ne hnc' hinc' (hFX ▸ hdist_IF)
    have hF_ne_Y : F ≠ Y := by
      have hinc_swap : IsIncircle Y X Z I r :=
        { radius_pos := hinc'.radius_pos
          subset_triangle := by rw [triangle_swap_left]; exact hinc'.subset_triangle
          dist_ab := by rw [geodesicSegment_comm]; exact hinc'.dist_ab
          dist_bc := by rw [geodesicSegment_comm]; exact hinc'.dist_ca
          dist_ca := by rw [geodesicSegment_comm]; exact hinc'.dist_bc }
      exact fun hFY ↦ incircle_dist_vertex_ne hnc'.swap_left hinc_swap (hFY ▸ hdist_IF)
    have hF_open : F ∈ openGeodesicSegment X Y :=
      mem_openGeodesicSegment_iff.mpr ⟨hF_seg, hF_ne_X, hF_ne_Y⟩
    have hnc_IXF : NonCollinearH I X F := by
      have h1 : NonCollinearH X F I := by
        refine nonCollinearH_mk hF_ne_X.symm fun hmem ↦ hI_off ?_
        have heq := range_geodesicLine_eq_of_mem hF_ne_X.symm
          (mem_range_geodesicLine_geodesicBetween_left X F)
          (mem_range_geodesicLine_geodesicBetween_right X F)
          ⟨0, geodesicLine_geodesicBetween_zero X Y⟩ ⟨t₀, rfl⟩
        rwa [← heq]
      exact h1.rotate.rotate
    have hnc_IYF : NonCollinearH I Y F := by
      have h1 : NonCollinearH Y F I := by
        refine nonCollinearH_mk hF_ne_Y.symm fun hmem ↦ hI_off ?_
        have heq := range_geodesicLine_eq_of_mem hF_ne_Y.symm
          (mem_range_geodesicLine_geodesicBetween_left Y F)
          (mem_range_geodesicLine_geodesicBetween_right Y F)
          ⟨dist X Y, geodesicLine_geodesicBetween_dist X Y⟩ ⟨t₀, rfl⟩
        rwa [← heq]
      exact h1.rotate.rotate
    have h90_X : interiorAngle F I X = π / 2 := by
      have hne0 : 0 ≠ t₀ := fun heq ↦ hF_ne_X (by
        dsimp only [F]; rw [← heq, geodesicLine_geodesicBetween_zero])
      have h := hperp hI_off 0 hne0
      rwa [geodesicLine_geodesicBetween_zero] at h
    have h90_Y : interiorAngle F I Y = π / 2 := by
      have hned : dist X Y ≠ t₀ := fun heq ↦ hF_ne_Y (by
        dsimp only [F]; rw [← heq, geodesicLine_geodesicBetween_dist])
      have h := hperp hI_off (dist X Y) hned
      rwa [geodesicLine_geodesicBetween_dist] at h
    exact ⟨F, hF_open, hdist_IF, isRightTriangleH_mk hnc_IXF h90_X,
      isRightTriangleH_mk hnc_IYF h90_Y⟩
  have hinc_rot1 : IsIncircle B C A I r :=
    { radius_pos := hinc.radius_pos
      subset_triangle := by rw [triangle_rotate A B C]; exact hinc.subset_triangle
      dist_ab := hinc.dist_bc
      dist_bc := hinc.dist_ca
      dist_ca := hinc.dist_ab }
  have hinc_rot2 : IsIncircle C A B I r :=
    { radius_pos := hinc.radius_pos
      subset_triangle := by
        rw [triangle_rotate B C A, triangle_rotate A B C]; exact hinc.subset_triangle
      dist_ab := hinc.dist_ca
      dist_bc := hinc.dist_ab
      dist_ca := hinc.dist_bc }
  obtain ⟨Fc, hFc, hdFc, hrtAFc, hrtBFc⟩ := hside hnc hinc
  obtain ⟨Fa, hFa, hdFa, hrtBFa, hrtCFa⟩ := hside hnc.rotate hinc_rot1
  obtain ⟨Fb, hFb, hdFb, hrtCFb, hrtAFb⟩ := hside hnc.rotate.rotate hinc_rot2
  exact ⟨Fc, Fa, Fb, hFc, hFa, hFb, hdFc, hdFa, hdFb,
    hrtAFc, hrtBFc, hrtBFa, hrtCFa, hrtCFb, hrtAFb⟩

/-- **Inradius upper bound (Lemma 6, `lem:inradius`, `main.tex:171-174`)**: Every inscribed circle
of a nondegenerate finite hyperbolic triangle has radius strictly less than `log √3`. -/
theorem inradius_lt_log_sqrt_three {A B C I : ℍ} {r : ℝ} (hnc : NonCollinearH A B C)
    (hinc : IsIncircle A B C I r) :
    r < Real.log (Real.sqrt 3) := by
  obtain ⟨Fc, Fa, Fb, _, _, _, hdFc, hdFa, hdFb,
    hrtAFc, hrtBFc, hrtBFa, hrtCFa, hrtCFb, hrtAFb⟩ := incircle_feet hnc hinc
  -- Step 1: `interiorAngle I A B + interiorAngle I B C + interiorAngle I C A = 2 * π`!
  have hsum2pi : interiorAngle I A B + interiorAngle I B C + interiorAngle I C A = 2 * π := by
    -- Move `I ↦ UpperHalfPlane.I` via `g : PSL(2, ℝ)` with `g • I = UpperHalfPlane.I`!
    set g : PSL(2, ℝ) := (geodesicBetween I A)⁻¹
    have hgI : g • I = UpperHalfPlane.I := inv_geodesicBetween_smul_left I A
    set A' := g • A
    set B' := g • B
    set C' := g • C
    have hIA : I ≠ A := hrtAFc.nonCollinear.ne_ab
    have hIB : I ≠ B := hrtBFc.nonCollinear.ne_ab
    have hIC : I ≠ C := hrtCFa.nonCollinear.ne_ab
    rw [← interiorAngle_smul g hIA hIB, ← interiorAngle_smul g hIB hIC,
      ← interiorAngle_smul g hIC hIA, hgI]
    have hIA' : A' ≠ UpperHalfPlane.I := fun h ↦ hIA.symm (MulAction.injective g (h.trans hgI.symm))
    have hIB' : B' ≠ UpperHalfPlane.I := fun h ↦ hIB.symm (MulAction.injective g (h.trans hgI.symm))
    have hIC' : C' ≠ UpperHalfPlane.I := fun h ↦ hIC.symm (MulAction.injective g (h.trans hgI.symm))
    set vA := velocity (geodesicBetween UpperHalfPlane.I A') 0
    set vB := velocity (geodesicBetween UpperHalfPlane.I B') 0
    set vC := velocity (geodesicBetween UpperHalfPlane.I C') 0
    have hvA0 : vA ≠ 0 := velocity_ne_zero _ 0
    have hvB0 : vB ≠ 0 := velocity_ne_zero _ 0
    have hvC0 : vC ≠ 0 := velocity_ne_zero _ 0
    set uA : ℂ := (‖vA‖⁻¹ : ℝ) • vA
    set uB : ℂ := (‖vB‖⁻¹ : ℝ) • vB
    set uC : ℂ := (‖vC‖⁻¹ : ℝ) • vC
    have huA : ‖uA‖ = 1 := by
      simp [uA, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvA0)]
    have huB : ‖uB‖ = 1 := by
      simp [uB, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvB0)]
    have huC : ‖uC‖ = 1 := by
      simp [uC, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvC0)]
    have hang_eq : ∀ (X Y : ℍ),
        interiorAngle UpperHalfPlane.I X Y =
          InnerProductGeometry.angle
            ((‖velocity (geodesicBetween UpperHalfPlane.I X) 0‖⁻¹ : ℝ) •
              velocity (geodesicBetween UpperHalfPlane.I X) 0)
            ((‖velocity (geodesicBetween UpperHalfPlane.I Y) 0‖⁻¹ : ℝ) •
              velocity (geodesicBetween UpperHalfPlane.I Y) 0) := by
      intro X Y
      rw [interiorAngle_def, geodesicAngle_def,
        InnerProductGeometry.angle_smul_right_of_pos _ _
          (inv_pos.mpr (norm_pos_iff.mpr (velocity_ne_zero _ 0))),
        InnerProductGeometry.angle_smul_left_of_pos _ _
          (inv_pos.mpr (norm_pos_iff.mpr (velocity_ne_zero _ 0)))]
    rw [hang_eq A' B', hang_eq B' C', hang_eq C' A']
    refine sum_angle_eq_two_pi_of_not_in_halfPlane huA huB huC ?_
    intro φ ⟨hφA, hφB, hφC⟩
    -- Rotate by `rφ := rotation (-φ / 2)`: multiplies velocities at `I` by `exp (-φ * I)`!
    set rφ : PSL(2, ℝ) := ↑(Matrix.SpecialLinearGroup.rotation (-φ / 2))
    have hrφI : rφ • UpperHalfPlane.I = UpperHalfPlane.I := by
      simp [rφ, UpperHalfPlane.pslMk_smul, rotation_smul_I]
    have hsmul_v : ∀ (X : ℍ), X ≠ UpperHalfPlane.I →
        velocity (geodesicBetween UpperHalfPlane.I (rφ • X)) 0 =
          Complex.exp (-(φ : ℂ) * Complex.I) * velocity (geodesicBetween UpperHalfPlane.I X) 0 := by
      intro X hX
      conv_lhs => rw [← hrφI]
      rw [geodesicBetween_smul rφ hX.symm, velocity_mul, geodesicLine_geodesicBetween_zero]
      have hsd : smulDeriv rφ UpperHalfPlane.I = Complex.exp (-(φ : ℂ) * Complex.I) := by
        have hv := velocity_rotation_zero (-φ / 2)
        rw [velocity_def, geodesicLine_zero, one_smul, Real.exp_zero, Complex.ofReal_one,
          mul_one] at hv
        have hexp : 2 * ((-φ / 2 : ℝ) : ℂ) * Complex.I = -(φ : ℂ) * Complex.I := by push_cast; ring
        rw [hexp] at hv
        exact mul_right_cancel₀ Complex.I_ne_zero (hv.trans (mul_comm _ _))
      rw [hsd]
    have hre_nonneg : ∀ (X : ℍ), X ≠ UpperHalfPlane.I →
        0 ≤ (((‖velocity (geodesicBetween UpperHalfPlane.I X) 0‖⁻¹ : ℝ) •
          velocity (geodesicBetween UpperHalfPlane.I X) 0) *
            Complex.exp (-(φ : ℂ) * Complex.I)).re →
        0 ≤ (rφ • X : ℍ).re := by
      intro X hX hre
      have hX' : rφ • X ≠ UpperHalfPlane.I := fun h ↦
        hX (MulAction.injective rφ (h.trans hrφI.symm))
      rw [← velocity_re_nonneg_iff_re_nonneg hX', hsmul_v X hX, mul_comm]
      have hpos : 0 < ‖velocity (geodesicBetween UpperHalfPlane.I X) 0‖ :=
        norm_pos_iff.mpr (velocity_ne_zero _ 0)
      rw [Complex.real_smul, mul_assoc, Complex.re_ofReal_mul] at hre
      exact nonneg_of_mul_nonneg_right hre (inv_pos.mpr hpos)
    have hA_re : 0 ≤ (rφ • A' : ℍ).re := hre_nonneg A' hIA' hφA
    have hB_re : 0 ≤ (rφ • B' : ℍ).re := hre_nonneg B' hIB' hφB
    have hC_re : 0 ≤ (rφ • C' : ℍ).re := hre_nonneg C' hIC' hφC
    -- All three vertices lie in `{z | 0 ≤ z.re}`, so the entire triangle does!
    have htri_re : ∀ z ∈ triangle (rφ • A') (rφ • B') (rφ • C'), 0 ≤ z.re := by
      intro z hz
      have hnc' : NonCollinearH (rφ • A') (rφ • B') (rφ • C') := (hnc.smul g).smul rφ
      have hpz : parabolaMap z ∈
          convexHull ℝ ({parabolaMap (rφ • A'), parabolaMap (rφ • B'),
            parabolaMap (rφ • C')} : Set ℂ) := by
        rw [← parabolaMap_image_triangle hnc']; exact ⟨z, hz, rfl⟩
      have hcv : Convex ℝ {w : ℂ | 0 ≤ w.re} := by
        intro x hx y hy a b ha hb _
        simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
        nlinarith
      have hsub : convexHull ℝ ({parabolaMap (rφ • A'), parabolaMap (rφ • B'),
            parabolaMap (rφ • C')} : Set ℂ) ⊆ {w : ℂ | 0 ≤ w.re} := by
        refine convexHull_min ?_ hcv
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl <;> simp [parabolaMap_re, hA_re, hB_re, hC_re]
      simpa [parabolaMap_re] using hsub hpz
    -- Yet `closedBall I r ⊆ triangle (rφ • A') (rφ • B') (rφ • C')`!
    have hball_sub : Metric.closedBall UpperHalfPlane.I r ⊆
        triangle (rφ • A') (rφ • B') (rφ • C') := by
      intro w hw
      have h1 : (rφ * g)⁻¹ • w ∈ Metric.closedBall I r := by
        rw [Metric.mem_closedBall] at hw ⊢
        rw [← (isometry_smul ℍ (rφ * g)).dist_eq, smul_inv_smul, mul_smul, hgI, hrφI]
        exact hw
      have h2 := hinc.subset_triangle h1
      have h3 : w ∈ (rφ * g) • triangle A B C :=
        ⟨(rφ * g)⁻¹ • w, h2, smul_inv_smul _ _⟩
      rwa [smul_triangle (rφ * g) hnc.ne_ab hnc.ne_bc hnc.ne_ac.symm,
        mul_smul, mul_smul, mul_smul] at h3
    -- Pick a point `q = mk ⟨-ε, 1⟩` with `0 < ε` small enough that `q ∈ closedBall I r`!
    set ε : ℝ := min 1 (Real.sinh (r / 2))
    have hε_pos : 0 < ε := lt_min zero_lt_one (Real.sinh_pos_iff.mpr (half_pos hinc.radius_pos))
    set q : ℍ := UpperHalfPlane.mk ⟨-ε, 1⟩ zero_lt_one
    have hq_ball : q ∈ Metric.closedBall UpperHalfPlane.I r := by
      rw [Metric.mem_closedBall]
      have hsh := UpperHalfPlane.sinh_half_dist q UpperHalfPlane.I
      have hcoe : dist (q : ℂ) UpperHalfPlane.I = ε := by
        rw [Complex.dist_eq, UpperHalfPlane.coe_I]
        have hsub : (q : ℂ) - Complex.I = (-ε : ℝ) := by
          apply Complex.ext <;> simp [q]
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hε_pos]
      rw [hcoe, show q.im = 1 from rfl, UpperHalfPlane.I_im, mul_one, Real.sqrt_one, mul_one] at hsh
      have hsh_le : Real.sinh (dist q UpperHalfPlane.I / 2) ≤ Real.sinh (r / 2) := by
        rw [hsh]; linarith [min_le_right 1 (Real.sinh (r / 2)), hε_pos]
      have hhalf : dist q UpperHalfPlane.I / 2 ≤ r / 2 := Real.sinh_le_sinh.mp hsh_le
      linarith
    have hq_re := htri_re q (hball_sub hq_ball)
    simp only [q, UpperHalfPlane.mk_re] at hq_re
    linarith
  -- Step 2: By triangle inequality for angles at `I`, at least one of the 6 right-triangle angles
  -- at `I` is `≥ π / 3`!
  have htri_ang : ∀ {X Y F : ℍ}, interiorAngle I X Y ≤
      interiorAngle I X F + interiorAngle I F Y := fun {X Y F} ↦ by
    simp only [interiorAngle_def, geodesicAngle_def]
    exact InnerProductGeometry.angle_le_angle_add_angle _ _ _
  have hsum6 : 2 * π ≤
      interiorAngle I A Fc + interiorAngle I B Fc +
      interiorAngle I B Fa + interiorAngle I C Fa +
      interiorAngle I C Fb + interiorAngle I A Fb := by
    have h1 := htri_ang (X := A) (Y := B) (F := Fc)
    have h2 := htri_ang (X := B) (Y := C) (F := Fa)
    have h3 := htri_ang (X := C) (Y := A) (F := Fb)
    rw [interiorAngle_comm I B Fc] at h1
    rw [interiorAngle_comm I C Fa] at h2
    rw [interiorAngle_comm I A Fb] at h3
    linarith
  -- Step 3: For ANY right triangle `IsRightTriangleH I V F` with `dist I F = r`,
  -- `π / 3 ≤ interiorAngle I V F → r < log √3`!
  have hbound_one : ∀ {V F : ℍ}, IsRightTriangleH I V F → dist I F = r →
      π / 3 ≤ interiorAngle I V F → r < Real.log (Real.sqrt 3) := by
    intro V F hrt hdF hge
    have htan := lemma_tangent_rule hrt.swap
    have hang_lt : interiorAngle I V F < π / 2 := hrt.swap.angle_lt_pi_div_two
    have htan_ge : Real.sqrt 3 ≤ Real.tan (interiorAngle I V F) := by
      have hpi3 : Real.tan (π / 3) = Real.sqrt 3 := Real.tan_pi_div_three
      rw [← hpi3]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hang_lt⟩ hge
    have hth_lt1 : Real.tanh (dist F V) < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
      exact Real.sinh_lt_cosh _
    rw [dist_comm F I, hdF] at htan
    have hsh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hinc.radius_pos
    have hsh_lt : Real.sinh r < 1 / Real.sqrt 3 := by
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
      have h1 : Real.sqrt 3 * Real.sinh r ≤ Real.tanh (dist F V) := by
        rw [htan, le_div_iff₀ hsh_pos] at htan_ge; exact htan_ge
      linarith
    have hsh_log : Real.sinh (Real.log (Real.sqrt 3)) = 1 / Real.sqrt 3 := by
      have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_log h3]
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [h3.ne']; linarith
    rw [← hsh_log] at hsh_lt
    exact Real.sinh_strictMono.lt_iff_lt.mp hsh_lt
  by_cases h1 : π / 3 ≤ interiorAngle I A Fc
  · exact hbound_one hrtAFc hdFc h1
  by_cases h2 : π / 3 ≤ interiorAngle I B Fc
  · exact hbound_one hrtBFc hdFc h2
  by_cases h3 : π / 3 ≤ interiorAngle I B Fa
  · exact hbound_one hrtBFa hdFa h3
  by_cases h4 : π / 3 ≤ interiorAngle I C Fa
  · exact hbound_one hrtCFa hdFa h4
  by_cases h5 : π / 3 ≤ interiorAngle I C Fb
  · exact hbound_one hrtCFb hdFb h5
  have h6 : π / 3 ≤ interiorAngle I A Fb := by push Not at h1 h2 h3 h4 h5; linarith
  exact hbound_one hrtAFb hdFb h6

/-- Barycentric characterization of `convexHull ℝ {p₁, p₂, p₃}` in `ℂ`. -/
theorem mem_convexHull_triple_iff (p₁ p₂ p₃ p : ℂ) :
    p ∈ convexHull ℝ ({p₁, p₂, p₃} : Set ℂ) ↔
      ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
        w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = p := by
  constructor
  · intro hp
    set T : Set ℂ := {q | ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
      w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = q}
    have hcv : Convex ℝ T := by
      rintro x ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, hasum, rfl⟩ y ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, hbsum, rfl⟩
        s t hs ht hst
      refine ⟨s * a₁ + t * b₁, s * a₂ + t * b₂, s * a₃ + t * b₃,
        by positivity, by positivity, by positivity, by linear_combination s * hasum + t * hbsum +
          hst,
        ?_⟩
      module
    have hsub : ({p₁, p₂, p₃} : Set ℂ) ⊆ T := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by module⟩
      · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by module⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by module⟩
    exact convexHull_min hsub hcv hp
  · rintro ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hsum, rfl⟩
    set S3 : Set ℂ := {p₁, p₂, p₃}
    by_cases h23 : w₂ + w₃ = 0
    · have hw20 : w₂ = 0 := by linarith
      have hw30 : w₃ = 0 := by linarith
      have hw11 : w₁ = 1 := by linarith
      rw [hw20, hw30, hw11, zero_smul, zero_smul, add_zero, add_zero, one_smul]
      exact subset_convexHull ℝ S3 (by simp [S3])
    · have h23_pos : 0 < w₂ + w₃ := lt_of_le_of_ne (by linarith) (Ne.symm h23)
      have hbc : (w₂ / (w₂ + w₃)) • p₂ + (w₃ / (w₂ + w₃)) • p₃ ∈ convexHull ℝ S3 :=
        (convex_convexHull ℝ S3)
          (subset_convexHull ℝ S3 (by simp [S3])) (subset_convexHull ℝ S3 (by simp [S3]))
          (div_nonneg hw₂ h23_pos.le) (div_nonneg hw₃ h23_pos.le)
          (by rw [← add_div, div_self h23_pos.ne'])
      have hall : w₁ • p₁ + (w₂ + w₃) • ((w₂ / (w₂ + w₃)) • p₂ + (w₃ / (w₂ + w₃)) • p₃) ∈
          convexHull ℝ S3 :=
        (convex_convexHull ℝ S3)
          (subset_convexHull ℝ S3 (by simp [S3])) hbc hw₁ h23_pos.le (by linarith)
      convert hall using 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23_pos.ne',
        mul_div_cancel₀ _ h23_pos.ne']
      module

/-- **Lemma 6 (`lem:inradius`, `main.tex:171-174`)**: Every non-collinear hyperbolic triangle
`A B C` has an inscribed circle touching all three sides, and its inradius satisfies
`r < log √3` (hence `r ≤ log √3`). -/
theorem lemma_inradius {A B C : ℍ} (hnc : NonCollinearH A B C) :
    ∃ (I : ℍ) (r : ℝ), IsIncircle A B C I r ∧ r ≤ Real.log (Real.sqrt 3) := by
  set L1 := Set.range (geodesicLine (geodesicBetween A B))
  set L2 := Set.range (geodesicLine (geodesicBetween B C))
  set L3 := Set.range (geodesicLine (geodesicBetween C A))
  let f : ℍ → ℝ :=
    fun z ↦ min (Metric.infDist z L1) (min (Metric.infDist z L2) (Metric.infDist z L3))
  have hf_cont : Continuous f :=
    (Metric.continuous_infDist_pt L1).min
      ((Metric.continuous_infDist_pt L2).min (Metric.continuous_infDist_pt L3))
  -- `triangle A B C` is compact and nonempty (homeomorphic via `parabolaMap` to the Euclidean
  -- triangle `convexHull ℝ {pA, pB, pC}`)!
  have hT_comp : IsCompact (triangle A B C) := by
    have hfin : ({parabolaMap A, parabolaMap B, parabolaMap C} : Set ℂ).Finite :=
      Set.toFinite _
    have hcomp_eucl : IsCompact (parabolaMap '' triangle A B C) := by
      rw [parabolaMap_image_triangle hnc]
      exact hfin.isCompact_convexHull (𝕜 := ℝ)
    exact isOpenEmbedding_parabolaMap.isInducing.isCompact_iff.mpr hcomp_eucl
  have hT_ne : (triangle A B C).Nonempty := ⟨A, left_mem_triangle A B C⟩
  obtain ⟨I, hI_tri, hI_max⟩ := hT_comp.exists_isMaxOn hT_ne hf_cont.continuousOn
  set r := f I
  -- Step 1: Show `r > 0` by evaluating `f` at the parabolic barycenter `M` of `A, B, C`!
  have hr_pos : 0 < r := by
    have hM_mem : (1 / 3 : ℝ) • parabolaMap A + (1 / 3 : ℝ) • parabolaMap B +
        (1 / 3 : ℝ) • parabolaMap C ∈ parabolaMap '' triangle A B C := by
      rw [parabolaMap_image_triangle hnc, mem_convexHull_triple_iff]
      exact ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    rcases hM_mem with ⟨M, hM_tri, hM_eq⟩
    have hnot_on : ∀ {X Y Z : ℍ}, NonCollinearH X Y Z →
        parabolaMap M = (1 / 3 : ℝ) • parabolaMap X + (1 / 3 : ℝ) • parabolaMap Y +
          (1 / 3 : ℝ) • parabolaMap Z →
        M ∉ Set.range (geodesicLine (geodesicBetween X Y)) := by
      intro X Y Z hnc' hMeq hM_on
      obtain ⟨t, ht⟩ := parabolaMap_mem_affineSpan_of_mem_range_geodesicLine hnc'.ne_ab hM_on
      have hpZ : parabolaMap Z = (3 * (1 - t) - 1) • parabolaMap X +
          (3 * t - 1) • parabolaMap Y := by
        have hsub : (1 / 3 : ℝ) • parabolaMap Z =
            ((1 - t) - 1 / 3) • parabolaMap X + (t - 1 / 3) • parabolaMap Y := by
          have : (1 / 3 : ℝ) • parabolaMap X + (1 / 3 : ℝ) • parabolaMap Y +
              (1 / 3 : ℝ) • parabolaMap Z = (1 - t) • parabolaMap X + t • parabolaMap Y :=
            hMeq.symm.trans ht
          -- Subtract `(1/3) pX + (1/3) pY`
          have hcalc : (1 / 3 : ℝ) • parabolaMap Z =
              ((1 / 3 : ℝ) • parabolaMap X + (1 / 3 : ℝ) • parabolaMap Y +
                (1 / 3 : ℝ) • parabolaMap Z) -
              ((1 / 3 : ℝ) • parabolaMap X + (1 / 3 : ℝ) • parabolaMap Y) := by module
          rw [hcalc, this]; module
        have h3 := congrArg ((3 : ℝ) • ·) hsub
        calc parabolaMap Z = (3 : ℝ) • ((1 / 3 : ℝ) • parabolaMap Z) := by module
          _ = (3 : ℝ) • (((1 - t) - 1 / 3) • parabolaMap X +
                (t - 1 / 3) • parabolaMap Y) := h3
          _ = (3 * (1 - t) - 1) • parabolaMap X + (3 * t - 1) • parabolaMap Y := by module
      -- Show `Z ∈ range (geodesicLine (geodesicBetween X Y))`!
      -- Note `parabolaMap Z` lies on the affine line through `parabolaMap X` and `parabolaMap Y`,
      -- which is the zero set of the linear functional `sideForm` in `(re, normSq)`!
      -- Even easier: `sideForm` of `geodesicBetween X Y` is an affine-linear function of
      -- `parabolaMap`!
      have hsf_aff : ∀ (g : PSL(2, ℝ)) (u v w : ℍ) (s : ℝ),
          parabolaMap w = (1 - s) • parabolaMap u + s • parabolaMap v →
          sideForm g w = (1 - s) * sideForm g u + s * sideForm g v := by
        intro g u v w s hw
        induction g using QuotientGroup.induction_on with | H G => ?_
        have hre : w.re = (1 - s) * u.re + s * v.re := by
          have := congrArg Complex.re hw
          simpa [parabolaMap_re, Complex.add_re, Complex.smul_re] using this
        have hns : Complex.normSq (w : ℂ) =
            (1 - s) * Complex.normSq (u : ℂ) + s * Complex.normSq (v : ℂ) := by
          have := congrArg Complex.im hw
          simpa [parabolaMap_im, Complex.add_im, Complex.smul_im] using this
        simp only [sideForm_mk, UpperHalfPlane.coe_re, hre, hns]
        ring
      have hsfX : sideForm (geodesicBetween X Y) X = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (mem_range_geodesicLine_geodesicBetween_left X Y)
      have hsfY : sideForm (geodesicBetween X Y) Y = 0 :=
        (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
          (mem_range_geodesicLine_geodesicBetween_right X Y)
      have hsfZ : sideForm (geodesicBetween X Y) Z = 0 := by
        have hpZ' : parabolaMap Z = (1 - (3 * t - 1)) • parabolaMap X +
            (3 * t - 1) • parabolaMap Y := by
          rw [hpZ]; congr 1; ring_nf
        rw [hsf_aff (geodesicBetween X Y) X Y Z (3 * t - 1) hpZ', hsfX, hsfY]; ring
      exact hnc'.notMem_range ((mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mpr hsfZ)
    have hM1 : M ∉ L1 := hnot_on hnc hM_eq
    have hM2 : M ∉ L2 := hnot_on hnc.rotate (by rw [hM_eq]; module)
    have hM3 : M ∉ L3 := hnot_on hnc.rotate.rotate (by rw [hM_eq]; module)
    have hp1 : 0 < Metric.infDist M L1 :=
      ((isometry_geodesicLine _).isClosedEmbedding.isClosed_range.notMem_iff_infDist_pos
        ⟨A, mem_range_geodesicLine_geodesicBetween_left A B⟩).mp hM1
    have hp2 : 0 < Metric.infDist M L2 :=
      ((isometry_geodesicLine _).isClosedEmbedding.isClosed_range.notMem_iff_infDist_pos
        ⟨B, mem_range_geodesicLine_geodesicBetween_left B C⟩).mp hM2
    have hp3 : 0 < Metric.infDist M L3 :=
      ((isometry_geodesicLine _).isClosedEmbedding.isClosed_range.notMem_iff_infDist_pos
        ⟨C, mem_range_geodesicLine_geodesicBetween_left C A⟩).mp hM3
    have hfM : 0 < f M := lt_min hp1 (lt_min hp2 hp3)
    exact hfM.trans_le (hI_max hM_tri)
  -- Step 2: `closedBall I r ⊆ triangle A B C`!
  have hball_sub : Metric.closedBall I r ⊆ triangle A B C := by
    intro z hz
    by_contra hz_not
    -- In `parabolaMap` coords, `segment (pI) (pz)` leaves the closed convex triangle at some
    -- boundary point `q ∈ geodesicSegment I z` on one of the 3 sides!
    -- Even cleaner: `triangle A B C` is the intersection of 3 closed half-planes determined by
    -- `sideForm` of `L1, L2, L3`! Since `I ∈ triangle` and `z ∉ triangle`, some side `L`
    -- strictly separates `I` and `z` (opposite signs of `sideForm`), so `geodesicSegment I z`
    -- meets `L` at some `q ≠ z` with `dist I q < dist I z ≤ r`, contradicting `r ≤ infDist I L`!
    have hsep : (∃ q ∈ geodesicSegment I z, q ≠ z ∧ (q ∈ L1 ∨ q ∈ L2 ∨ q ∈ L3)) := by
      -- By compactness of `[0, dist I z]`, let `t₀ = sup {t ∈ [0, dist I z] | γ t ∈ triangle A B
      -- C}`.
      -- Then `q = γ t₀` lies on `frontier (triangle A B C) ⊆ L1 ∪ L2 ∪ L3`!
      set γ : ℝ → ℍ := fun t ↦ geodesicLine (geodesicBetween I z) t
      have hIz : I ≠ z := fun heq ↦ hz_not (heq ▸ hI_tri)
      set S : Set ℝ := Set.Icc (0 : ℝ) (dist I z) ∩ γ ⁻¹' triangle A B C
      have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, dist_nonneg⟩, by
        simpa [γ, geodesicLine_geodesicBetween_zero] using hI_tri⟩
      have hS_comp : IsCompact S :=
        isCompact_Icc.inter_right (hT_comp.isClosed.preimage (isometry_geodesicLine _).continuous)
      obtain ⟨t₀, ⟨⟨ht0_0, ht0_d⟩, hq_tri⟩, ht0_max⟩ := hS_comp.exists_isMaxOn hS_ne continuousOn_id
      have ht0_lt : t₀ < dist I z := lt_of_le_of_ne ht0_d fun heq ↦ hz_not (by
        simpa [γ, heq, geodesicLine_geodesicBetween_dist] using hq_tri)
      set q := γ t₀
      have hq_seg : q ∈ geodesicSegment I z :=
        (mem_geodesicSegment_iff I z q).mpr ⟨t₀, ⟨ht0_0, ht0_d⟩, rfl⟩
      have hq_ne_z : q ≠ z := fun heq ↦ ht0_lt.ne (geodesicLine_injective _ (heq.trans
        (geodesicLine_geodesicBetween_dist I z).symm))
      -- Show `q ∈ L1 ∪ L2 ∪ L3`! If not, `q` lies strictly inside `triangle A B C` (all 3
      -- barycentric coordinates `> 0`), so `γ (t₀ + δ) ∈ triangle A B C` for small `δ > 0`!
      refine ⟨q, hq_seg, hq_ne_z, ?_⟩
      by_contra hnot
      push Not at hnot
      -- Since `q ∈ triangle A B C` and `q ∉ L1 ∪ L2 ∪ L3`, `parabolaMap q` is an interior point
      -- of `convexHull {pA, pB, pC}` (all 3 barycentric weights are strictly positive)!
      have hq_in_open : q ∈ interior (triangle A B C) := by
        -- Write `parabolaMap q = wA • pA + wB • pB + wC • pC` with `wA, wB, wC ≥ 0`, sum 1.
        -- Since `q ∉ L1`, `sideForm (geodesicBetween A B) q ≠ 0`, so `wC ≠ 0`, etc.!
        have hopen_sub : ∀ (p : ℂ), p ∈ convexHull ℝ ({parabolaMap A, parabolaMap B,
            parabolaMap C} : Set ℂ) →
            (∀ u : ℍ, parabolaMap u = p → u ∉ L1 ∧ u ∉ L2 ∧ u ∉ L3) →
            p ∈ interior (convexHull ℝ ({parabolaMap A, parabolaMap B,
              parabolaMap C} : Set ℂ)) := by
          intro p hp hnot_p
          -- Express `p = wA • pA + wB • pB + wC • pC`:
          have h3 := (mem_convexHull_triple_iff (parabolaMap A) (parabolaMap B)
            (parabolaMap C) p).mp hp
          rcases h3 with ⟨wA, wB, wC, hwA, hwB, hwC, hsum, hcomb⟩
          -- All three weights are strictly positive (e.g., if `wC = 0`, `p ∈ segment pA pB`, so `q
          -- ∈ L1`!)
          have hwC_pos : 0 < wC := lt_of_le_of_ne hwC fun h0 ↦ by
            have hseg : p ∈ segment ℝ (parabolaMap A) (parabolaMap B) :=
              ⟨wA, wB, hwA, hwB, by linarith, by
                rw [← h0, zero_smul, add_zero] at hcomb; exact hcomb⟩
            rw [← parabolaMap_image_geodesicSegment] at hseg
            rcases hseg with ⟨u, hu, hpu⟩
            exact (hnot_p u hpu).1 (geodesicSegment_subset_range_geodesicLine A B hu)
          have hwA_pos : 0 < wA := lt_of_le_of_ne hwA fun h0 ↦ by
            have hseg : p ∈ segment ℝ (parabolaMap B) (parabolaMap C) :=
              ⟨wB, wC, hwB, hwC, by linarith, by
                rw [← h0, zero_smul, zero_add] at hcomb; exact hcomb⟩
            rw [← parabolaMap_image_geodesicSegment] at hseg
            rcases hseg with ⟨u, hu, hpu⟩
            exact (hnot_p u hpu).2.1 (geodesicSegment_subset_range_geodesicLine B C hu)
          have hwB_pos : 0 < wB := lt_of_le_of_ne hwB fun h0 ↦ by
            have hseg : p ∈ segment ℝ (parabolaMap C) (parabolaMap A) :=
              ⟨wC, wA, hwC, hwA, by linarith, by
                rw [← h0, zero_smul, add_zero] at hcomb; rw [add_comm]; exact hcomb⟩
            rw [← parabolaMap_image_geodesicSegment] at hseg
            rcases hseg with ⟨u, hu, hpu⟩
            exact (hnot_p u hpu).2.2 (geodesicSegment_subset_range_geodesicLine C A hu)
          -- The 2×2 determinant `det(pB - pA, pC - pA) ≠ 0` since `A, B, C` are non-collinear!
          set u1 : ℂ := parabolaMap B - parabolaMap A
          set u2 : ℂ := parabolaMap C - parabolaMap A
          set det : ℝ := u1.re * u2.im - u1.im * u2.re
          have hdet_ne : det ≠ 0 := by
            intro hdet0
            have hu1_ne : u1 ≠ 0 := sub_ne_zero.mpr (parabolaMap_injective.ne hnc.ne_ab.symm)
            -- Then `u2 = λ • u1` for some `λ : ℝ`, so `pC` lies on the affine line `pA, pB`!
            have hlin : ∃ lam : ℝ, u2 = lam • u1 := by
              by_cases hr : u1.re ≠ 0
              · refine ⟨u2.re / u1.re, Complex.ext ?_ ?_⟩
                · simp [Complex.real_smul, div_mul_cancel₀ _ hr]
                · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im,
                    zero_mul, add_zero]
                  field_simp [hr]; linarith
              · push Not at hr
                have hi : u1.im ≠ 0 := fun h0 ↦ hu1_ne (Complex.ext hr h0)
                refine ⟨u2.im / u1.im, Complex.ext ?_ ?_⟩
                · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im,
                    zero_mul, sub_zero, hr, mul_zero]
                  have : u1.im * u2.re = 0 := by
                    dsimp only [det] at hdet0; rw [hr, zero_mul] at hdet0; linarith
                  exact (mul_eq_zero.mp this).resolve_left hi
                · simp [Complex.real_smul, div_mul_cancel₀ _ hi]
            rcases hlin with ⟨lam, hlam⟩
            have hpC : parabolaMap C = (1 - lam) • parabolaMap A + lam • parabolaMap B := by
              have : parabolaMap C - parabolaMap A = lam • (parabolaMap B - parabolaMap A) := hlam
              calc parabolaMap C = parabolaMap A + (parabolaMap C - parabolaMap A) := by ring
                _ = parabolaMap A + lam • (parabolaMap B - parabolaMap A) := by rw [this]
                _ = (1 - lam) • parabolaMap A + lam • parabolaMap B := by module
            have hsfC : sideForm (geodesicBetween A B) C = 0 := by
              set g := geodesicBetween A B
              have hsfA : sideForm g A = 0 :=
                (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
                  (mem_range_geodesicLine_geodesicBetween_left A B)
              have hsfB : sideForm g B = 0 :=
                (mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mp
                  (mem_range_geodesicLine_geodesicBetween_right A B)
              have haff : sideForm g C = (1 - lam) * sideForm g A + lam * sideForm g B := by
                induction g using QuotientGroup.induction_on with | H G => ?_
                have hre : C.re = (1 - lam) * A.re + lam * B.re := by
                  have := congrArg Complex.re hpC
                  simpa [parabolaMap_re, Complex.add_re, Complex.smul_re] using this
                have hns : Complex.normSq (C : ℂ) =
                    (1 - lam) * Complex.normSq (A : ℂ) + lam * Complex.normSq (B : ℂ) := by
                  have := congrArg Complex.im hpC
                  simpa [parabolaMap_im, Complex.add_im, Complex.smul_im] using this
                simp only [sideForm_mk, UpperHalfPlane.coe_re, hre, hns]; ring
              rw [haff, hsfA, hsfB]; ring
            exact hnc.notMem_range ((mem_range_geodesicLine_iff_sideForm_eq_zero _ _).mpr hsfC)
          -- Open ball around `p` stays inside `convexHull {pA, pB, pC}` by continuity of
          -- barycentric coords!
          let coordB : ℂ → ℝ := fun x ↦ ((x - parabolaMap A).re * u2.im -
            (x - parabolaMap A).im * u2.re) / det
          let coordC : ℂ → ℝ := fun x ↦ (u1.re * (x - parabolaMap A).im -
            u1.im * (x - parabolaMap A).re) / det
          let coordA : ℂ → ℝ := fun x ↦ 1 - coordB x - coordC x
          have hcomb_eq : ∀ x : ℂ, coordA x • parabolaMap A + coordB x • parabolaMap B +
              coordC x • parabolaMap C = x := by
            intro x
            have hx_eq : coordB x • u1 + coordC x • u2 = x - parabolaMap A := by
              apply Complex.ext
              · simp only [coordB, coordC, Complex.add_re, Complex.real_smul, Complex.mul_re,
                  Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
                field_simp [hdet_ne]; dsimp only [det]; ring
              · simp only [coordB, coordC, Complex.add_im, Complex.real_smul, Complex.mul_im,
                  Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im]
                field_simp [hdet_ne]; dsimp only [det]; ring
            calc coordA x • parabolaMap A + coordB x • parabolaMap B + coordC x • parabolaMap C
                = parabolaMap A + (coordB x • u1 + coordC x • u2) := by
                  dsimp only [coordA, u1, u2]; module
              _ = parabolaMap A + (x - parabolaMap A) := by rw [hx_eq]
              _ = x := by ring
          have hB_p : coordB p = wB := by
            have hdiff : p - parabolaMap A = wB • u1 + wC • u2 := by
              rw [← hcomb]; dsimp only [u1, u2]; have : wA = 1 - wB - wC := by linarith
              rw [this]; module
            simp only [coordB, hdiff, Complex.add_re, Complex.add_im, Complex.real_smul,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, add_zero]
            field_simp [hdet_ne]; dsimp only [det]; ring
          have hC_p : coordC p = wC := by
            have hdiff : p - parabolaMap A = wB • u1 + wC • u2 := by
              rw [← hcomb]; dsimp only [u1, u2]; have : wA = 1 - wB - wC := by linarith
              rw [this]; module
            simp only [coordC, hdiff, Complex.add_re, Complex.add_im, Complex.real_smul,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, add_zero]
            field_simp [hdet_ne]; dsimp only [det]; ring
          have hA_p : coordA p = wA := by dsimp only [coordA]; rw [hB_p, hC_p]; linarith
          set U : Set ℂ := {x | 0 < coordA x ∧ 0 < coordB x ∧ 0 < coordC x}
          have hU_open : IsOpen U := by
            have hcA : Continuous coordA := by unfold coordA coordB coordC; fun_prop
            have hcB : Continuous coordB := by unfold coordB; fun_prop
            have hcC : Continuous coordC := by unfold coordC; fun_prop
            exact (isOpen_lt continuous_const hcA).inter
              ((isOpen_lt continuous_const hcB).inter (isOpen_lt continuous_const hcC))
          have hp_U : p ∈ U := ⟨hA_p ▸ hwA_pos, hB_p ▸ hwB_pos, hC_p ▸ hwC_pos⟩
          have hU_sub : U ⊆ convexHull ℝ ({parabolaMap A, parabolaMap B,
            parabolaMap C} : Set ℂ) := by
            intro x ⟨hxa, hxb, hxc⟩
            exact (mem_convexHull_triple_iff _ _ _ x).mpr
              ⟨coordA x, coordB x, coordC x, hxa.le, hxb.le, hxc.le,
                by dsimp only [coordA]; ring, hcomb_eq x⟩
          exact mem_interior.mpr ⟨U, hU_sub, hU_open, hp_U⟩
        have hopen_q := hopen_sub (parabolaMap q)
          (by rw [← parabolaMap_image_triangle hnc]; exact ⟨q, hq_tri, rfl⟩)
          (fun u hu ↦ by rw [parabolaMap_injective hu]; exact ⟨hnot.1, hnot.2.1, hnot.2.2⟩)
        rw [mem_interior] at hopen_q ⊢
        rcases hopen_q with ⟨U, hU_sub, hU_open, hqU⟩
        refine ⟨parabolaMap ⁻¹' U, ?_, hU_open.preimage isOpenEmbedding_parabolaMap.continuous, hqU⟩
        intro u hu
        have h1 : parabolaMap u ∈ parabolaMap '' triangle A B C := by
          rw [parabolaMap_image_triangle hnc]; exact hU_sub hu
        rcases h1 with ⟨u', hu', heq⟩
        rwa [← parabolaMap_injective heq]
      -- Since `γ` is continuous and `q = γ t₀ ∈ interior (triangle A B C)`, `γ t ∈ triangle A B C`
      -- for some `t ∈ (t₀, dist I z]`, contradicting maximality of `t₀`!
      have hpre_open : IsOpen (γ ⁻¹' interior (triangle A B C)) :=
        isOpen_interior.preimage (isometry_geodesicLine _).continuous
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open t₀ hq_in_open
      set t₁ := min (dist I z) (t₀ + δ / 2)
      have ht1_gt : t₀ < t₁ := lt_min ht0_lt (by linarith)
      have ht1_mem : t₁ ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht1_gt)]
        linarith [min_le_right (dist I z) (t₀ + δ / 2)]
      have ht1_S : t₁ ∈ S := ⟨⟨by linarith, min_le_left _ _⟩,
        interior_subset (s := triangle A B C) (hδ_sub ht1_mem)⟩
      exact ht1_gt.not_ge (ht0_max ht1_S)
    rcases hsep with ⟨q, hq_seg, hq_ne_z, hq_L⟩
    have hq_dist_lt : dist I q < dist I z := by
      rw [mem_geodesicSegment_iff] at hq_seg
      rcases hq_seg with ⟨t, ⟨ht0, htd⟩, rfl⟩
      have ht_lt : t < dist I z := lt_of_le_of_ne htd fun heq ↦
        hq_ne_z (by rw [heq, geodesicLine_geodesicBetween_dist])
      have h0 : I = geodesicLine (geodesicBetween I z) 0 :=
        (geodesicLine_geodesicBetween_zero I z).symm
      calc dist I (geodesicLine (geodesicBetween I z) t)
          = dist (geodesicLine (geodesicBetween I z) 0) (geodesicLine (geodesicBetween I z) t) :=
            congrArg (fun x ↦ dist x _) h0
        _ = t := by rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg ht0]
        _ < dist I z := ht_lt
    have hz_le : dist I z ≤ r := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp hz
    rcases hq_L with hq1 | hq2 | hq3
    · have : r ≤ dist I q := (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem hq1)
      linarith
    · have : r ≤ dist I q :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (Metric.infDist_le_dist_of_mem hq2)
      linarith
    · have : r ≤ dist I q :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (Metric.infDist_le_dist_of_mem hq3)
      linarith
  -- Step 3: Show `infDist I L1 = r`, `infDist I L2 = r`, and `infDist I L3 = r` by nudging `I`
  -- away from the opposite vertex using `infDist_geodesicLine_ray_strictMono`!
  have hall_eq : ∀ {V : ℍ} {g1 g2 g3 : PSL(2, ℝ)},
      V ∈ Set.range (geodesicLine g1) → V ∈ Set.range (geodesicLine g2) →
      r ≤ Metric.infDist I (Set.range (geodesicLine g1)) →
      r ≤ Metric.infDist I (Set.range (geodesicLine g2)) →
      (∀ u ∈ triangle A B C,
        min (Metric.infDist u (Set.range (geodesicLine g1)))
          (min (Metric.infDist u (Set.range (geodesicLine g2)))
            (Metric.infDist u (Set.range (geodesicLine g3)))) ≤ r) →
      Metric.infDist I (Set.range (geodesicLine g3)) ≤ r := by
    intro V g1 g2 g3 hV1 hV2 h1 h2 hmax_g
    by_contra hgt; push Not at hgt
    have hI_off1 : I ∉ Set.range (geodesicLine g1) := fun hmem ↦ by
      rw [Metric.infDist_zero_of_mem hmem] at h1; linarith
    have hI_off2 : I ∉ Set.range (geodesicLine g2) := fun hmem ↦ by
      rw [Metric.infDist_zero_of_mem hmem] at h2; linarith
    set δ : ℝ := min (r / 2) ((Metric.infDist I (Set.range (geodesicLine g3)) - r) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hgt))
    set I' : ℍ := geodesicLine (geodesicBetween V I) (dist V I + δ)
    have hdist_II' : dist I I' = δ := by
      have hI_eq : I = geodesicLine (geodesicBetween V I) (dist V I) :=
        (geodesicLine_geodesicBetween_dist V I).symm
      conv_lhs => rw [hI_eq]
      rw [dist_geodesicLine, show dist V I - (dist V I + δ) = -δ by ring, abs_neg,
        abs_of_pos hδ_pos]
    have hI'_tri : I' ∈ triangle A B C := by
      refine hball_sub (Metric.mem_closedBall.mpr ?_)
      rw [dist_comm, hdist_II']
      have hδ_le : δ ≤ r / 2 := min_le_left _ _
      linarith
    have h1' : r < Metric.infDist I' (Set.range (geodesicLine g1)) :=
      h1.trans_lt (infDist_geodesicLine_ray_strictMono hV1 hI_off1 (by linarith))
    have h2' : r < Metric.infDist I' (Set.range (geodesicLine g2)) :=
      h2.trans_lt (infDist_geodesicLine_ray_strictMono hV2 hI_off2 (by linarith))
    have h3' : r < Metric.infDist I' (Set.range (geodesicLine g3)) := by
      have hlip := Metric.infDist_le_infDist_add_dist (x := I) (y := I')
        (s := Set.range (geodesicLine g3))
      rw [hdist_II'] at hlip
      linarith [min_le_right (r / 2) ((Metric.infDist I (Set.range (geodesicLine g3)) - r) / 2)]
    have hmin_gt : r < min (Metric.infDist I' (Set.range (geodesicLine g1)))
        (min (Metric.infDist I' (Set.range (geodesicLine g2)))
          (Metric.infDist I' (Set.range (geodesicLine g3)))) :=
      lt_min h1' (lt_min h2' h3')
    linarith [hmax_g I' hI'_tri]
  have hd1 : Metric.infDist I L1 = r := le_antisymm
    (hall_eq (V := C) (g1 := geodesicBetween B C) (g2 := geodesicBetween C A)
      (g3 := geodesicBetween A B)
      (mem_range_geodesicLine_geodesicBetween_right B C)
      (mem_range_geodesicLine_geodesicBetween_left C A)
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
      (fun u hu ↦ by
        have h := hI_max hu
        dsimp only [f] at h
        have : min (Metric.infDist u L2) (min (Metric.infDist u L3) (Metric.infDist u L1)) =
            min (Metric.infDist u L1) (min (Metric.infDist u L2) (Metric.infDist u L3)) := by
          rw [min_left_comm, min_comm (Metric.infDist u L3), min_left_comm, min_assoc]
        rwa [this]))
    (min_le_left _ _)
  have hd2 : Metric.infDist I L2 = r := le_antisymm
    (hall_eq (V := A) (g1 := geodesicBetween C A) (g2 := geodesicBetween A B)
      (g3 := geodesicBetween B C)
      (mem_range_geodesicLine_geodesicBetween_right C A)
      (mem_range_geodesicLine_geodesicBetween_left A B)
      ((min_le_right _ _).trans (min_le_right _ _))
      (min_le_left _ _)
      (fun u hu ↦ by
        have h := hI_max hu
        dsimp only [f] at h
        have : min (Metric.infDist u L3) (min (Metric.infDist u L1) (Metric.infDist u L2)) =
            min (Metric.infDist u L1) (min (Metric.infDist u L2) (Metric.infDist u L3)) := by
          rw [min_comm (Metric.infDist u L3), min_assoc]
        rwa [this]))
    ((min_le_right _ _).trans (min_le_left _ _))
  have hd3 : Metric.infDist I L3 = r := le_antisymm
    (hall_eq (V := B) (g1 := geodesicBetween A B) (g2 := geodesicBetween B C)
      (g3 := geodesicBetween C A)
      (mem_range_geodesicLine_geodesicBetween_right A B)
      (mem_range_geodesicLine_geodesicBetween_left B C)
      (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))
      (fun u hu ↦ hI_max hu))
    ((min_le_right _ _).trans (min_le_right _ _))
  -- Step 4: For each side, the foot on `L` lies in `closedBall I r ⊆ triangle A B C`, hence on
  -- `geodesicSegment`, giving `infDist I (geodesicSegment ...) = r`!
  have hseg_eq : ∀ {X Y Z : ℍ}, NonCollinearH X Y Z →
      triangle X Y Z = triangle A B C →
      Metric.infDist I (Set.range (geodesicLine (geodesicBetween X Y))) = r →
      Metric.infDist I (geodesicSegment X Y) = r := by
    intro X Y Z hnc' htri hL
    obtain ⟨t₀, hinf_eq, _, _⟩ := exists_foot_geodesicLine (geodesicBetween X Y) I
    have hdist_F : dist I (geodesicLine (geodesicBetween X Y) t₀) = r := hinf_eq.symm.trans hL
    have hF_seg : geodesicLine (geodesicBetween X Y) t₀ ∈ geodesicSegment X Y := by
      rw [← triangle_inter_range_geodesicLine hnc'.ne_ab hnc'.notMem_range, htri]
      exact ⟨hball_sub (Metric.mem_closedBall.mpr (by rw [dist_comm, hdist_F])), ⟨t₀, rfl⟩⟩
    exact le_antisymm ((Metric.infDist_le_dist_of_mem hF_seg).trans hdist_F.le)
      (hL ▸ Metric.infDist_le_infDist_of_subset
        (geodesicSegment_subset_range_geodesicLine X Y) ⟨X, left_mem_geodesicSegment X Y⟩)
  have hinc : IsIncircle A B C I r :=
    { radius_pos := hr_pos
      subset_triangle := hball_sub
      dist_ab := hseg_eq hnc rfl hd1
      dist_bc := hseg_eq hnc.rotate (triangle_rotate A B C) hd2
      dist_ca := hseg_eq hnc.rotate.rotate
        ((triangle_rotate B C A).trans (triangle_rotate A B C)) hd3 }
  exact ⟨I, r, hinc, (inradius_lt_log_sqrt_three hnc hinc).le⟩


end Papers.arxiv_2108_07441
