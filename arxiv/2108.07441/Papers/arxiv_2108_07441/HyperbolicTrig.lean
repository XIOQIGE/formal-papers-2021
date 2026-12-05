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

public import Papers.arxiv_2108_07441.ParabolicBridge

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Orientation
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Semicircle
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle.Convex

/-!
# Hyperbolic Trigonometry and Triangle Area Bounds (Lemmas 1, 3, 4, and 5)

This module proves the hyperbolic triangle trigonometry and area results from Section 2 of
David Eppstein's *"Limitations on Realistic Hyperbolic Graph Drawing"* (`arXiv:2108.07441`):

* **Lemma 1 (`lem:max-triangle-area`, `main.tex:68-71`)**: `lemma_max_triangle_area` and
  `lemma_max_triangle_area_lt`.
* **Hyperbolic Law of Cosines** (`cosh_dist_law_of_cosines`) and right-triangle formulas.
* **Lemma 3 (`lem:tangent-rule`, `main.tex:86-90`)**: `lemma_tangent_rule`.
* **Exact right-triangle area** `toReal_volume_right_triangle`
  (`2 * arctan (tanh (x / 2) * tanh (y / 2))`) and **Lemma 4 (`lem:right-area`, `main.tex:96-99`)**:
  `lemma_right_area`.
* **Lemma 5 (`lem:height-to-area`, `main.tex:105-108`)**: `lemma_height_to_area` and the
  base-height lower bound `triangle_area_ge_base_mul_height`.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

/-! ### 3. Lemma 1 (`lem:max-triangle-area`) -/

/-- **Lemma 1 (`lem:max-triangle-area`, `main.tex:68-71`)**: Every hyperbolic triangle has area at
most `π` (and strictly less than `π` for non-collinear finite vertices). -/
theorem lemma_max_triangle_area_lt {A B C : ℍ} (hnc : NonCollinearH A B C) :
    (volume (triangle A B C)).toReal < π := by
  rw [volume_triangle hnc.ne_ab hnc.notMem_range]
  have hsum : interiorAngle A B C + interiorAngle B C A + interiorAngle C A B ≤ π :=
    interiorAngle_add_add_le_pi hnc.ne_ab hnc.notMem_range
  have hposA : 0 < interiorAngle A B C := interiorAngle_pos hnc.notMem_range
  have hposB : 0 < interiorAngle B C A := interiorAngle_pos hnc.rotate.notMem_range
  have hposC : 0 < interiorAngle C A B := interiorAngle_pos hnc.rotate.rotate.notMem_range
  rw [ENNReal.toReal_ofReal (by linarith)]
  linarith

/-- **Lemma 1 (`lem:max-triangle-area`, `main.tex:68-71`)**: Every nondegenerate hyperbolic
triangle has hyperbolic area at most `π`. -/
theorem lemma_max_triangle_area {A B C : ℍ} (hnc : NonCollinearH A B C) :
    volume (triangle A B C) ≤ ENNReal.ofReal π := by
  rw [volume_triangle hnc.ne_ab hnc.notMem_range]
  apply ENNReal.ofReal_le_ofReal
  linarith [interiorAngle_nonneg A B C, interiorAngle_nonneg B C A, interiorAngle_nonneg C A B]

/-! ### 4. Hyperbolic Law of Cosines and Lemma 3 (`lem:tangent-rule`) -/

/-- **Hyperbolic Law of Cosines** in `ℍ`: for any non-collinear triangle `A, B, C : ℍ`,
`cosh (dist B C) = cosh (dist A B) * cosh (dist A C) -
  sinh (dist A B) * sinh (dist A C) * cos (interiorAngle A B C)`. -/
theorem cosh_dist_law_of_cosines {A B C : ℍ} (hnc : NonCollinearH A B C) :
    Real.cosh (dist B C) =
      Real.cosh (dist A B) * Real.cosh (dist A C) -
        Real.sinh (dist A B) * Real.sinh (dist A C) * Real.cos (interiorAngle A B C) := by
  -- Reduce to normal form: `A ↦ I`, `B ↦ geodesicLine 1 d`, `C ↦ C'` with `0 < C'.re`!
  suffices hnorm : ∀ {d : ℝ} {z : ℍ}, 0 < d → 0 < z.re →
      Real.cosh (dist (geodesicLine 1 d) z) =
        Real.cosh d * Real.cosh (dist UpperHalfPlane.I z) -
          Real.sinh d * Real.sinh (dist UpperHalfPlane.I z) *
            Real.cos (interiorAngle UpperHalfPlane.I (geodesicLine 1 d) z) by
    set k : PSL(2, ℝ) := (geodesicBetween A B)⁻¹
    have hkA : k • A = UpperHalfPlane.I := inv_geodesicBetween_smul_left A B
    have hkB : k • B = geodesicLine 1 (dist A B) := inv_geodesicBetween_smul_right A B
    have hd_pos : 0 < dist A B := dist_pos.mpr hnc.ne_ab
    have hkCre : (k • C).re ≠ 0 := by
      intro h0
      apply hnc.notMem_range
      have : k • C ∈ Set.range (geodesicLine 1) :=
        (mem_range_geodesicLine_iff 1 (k • C)).mpr (by simpa using h0)
      rcases this with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have := congrArg (geodesicBetween A B • ·) ht
      simpa [k, smul_geodesicLine] using this
    rcases lt_or_gt_of_ne hkCre with hneg | hpos
    · -- Reflect `u := k • C` across the imaginary axis via `w := ⟨-u.re, u.im⟩`.
      set u : ℍ := k • C
      set w : ℍ := UpperHalfPlane.mk ⟨-u.re, u.im⟩ u.im_pos
      have hwre : 0 < w.re := by simp [w, hneg]
      have h1 := hnorm hd_pos hwre
      have hdist_refl : ∀ (t : ℝ), dist (geodesicLine 1 t) w = dist (geodesicLine 1 t) u := by
        intro t
        have hch : Real.cosh (dist (geodesicLine 1 t) w) =
            Real.cosh (dist (geodesicLine 1 t) u) := by
          rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
          simp [w, geodesicLine_one_apply]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (cosh_strictMonoOn_nonneg dist_nonneg hlt).ne hch
        · exact (cosh_strictMonoOn_nonneg dist_nonneg hgt).ne' hch
      have hd1 : dist (geodesicLine 1 (dist A B)) w = dist B C := by
        rw [hdist_refl, ← hkB, (isometry_smul ℍ k).dist_eq]
      have hd2 : dist UpperHalfPlane.I w = dist A C := by
        rw [show UpperHalfPlane.I = geodesicLine 1 0 by simp [geodesicLine_zero], hdist_refl,
          geodesicLine_zero, one_smul, ← hkA, (isometry_smul ℍ k).dist_eq]
      have hang : interiorAngle UpperHalfPlane.I (geodesicLine 1 (dist A B)) w =
          interiorAngle A B C := by
        rw [← interiorAngle_smul k hnc.ne_ab hnc.ne_ac, hkA, hkB]
        rw [interiorAngle_I_geodesicLine_one hd_pos hwre]
        have hre_u : UpperHalfPlane.I.re ≠ u.re := by
          simpa [UpperHalfPlane.I_re] using hneg.ne'
        obtain ⟨μ, hμ, hv⟩ := exists_velocity_geodesicBetween_zero_eq hre_u
        rw [UpperHalfPlane.I_re, sub_zero] at hμ
        have hμ_pos : 0 < μ := by nlinarith
        have hv1 : velocity (geodesicBetween UpperHalfPlane.I (geodesicLine 1 (dist A B))) 0 =
            (1 : ℝ) * (Complex.I * 1) := by
          rw [geodesicBetween_I_geodesicLine_one hd_pos, velocity_one]; simp
        have hv2 : velocity (geodesicBetween UpperHalfPlane.I u) 0 =
            (μ : ℝ) * (Complex.I * (UpperHalfPlane.I - circleCenter UpperHalfPlane.I u)) := by
          rw [hv]
        have hne_c : (UpperHalfPlane.I : ℂ) - circleCenter UpperHalfPlane.I u ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ by simpa using congrArg Complex.im h
        rw [interiorAngle_eq_angle_of_velocity_eq one_pos hμ_pos hv1 hv2,
          Complex.angle_mul_left Complex.I_ne_zero, Complex.angle_one_left hne_c,
          Complex.arg_of_im_pos (by simp), abs_of_nonneg (Real.arccos_nonneg _),
          ← RCLike.normSq_to_complex, RCLike.sqrt_normSq_eq_norm]
        have hcc_eq : circleCenter UpperHalfPlane.I u = -circleCenter UpperHalfPlane.I w := by
          simp only [circleCenter_def, w, UpperHalfPlane.coe_I, UpperHalfPlane.I_re, sub_zero,
            UpperHalfPlane.mk_re, Complex.normSq_apply, coe_re, coe_im]
          ring
        have hns_eq : Complex.normSq ((UpperHalfPlane.I : ℂ) - circleCenter UpperHalfPlane.I u) =
            Complex.normSq ((UpperHalfPlane.I : ℂ) - circleCenter UpperHalfPlane.I w) := by
          rw [hcc_eq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_I,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_neg,
            Complex.neg_re, Complex.neg_im, sub_zero]
          ring
        have hnorm_eq : ‖(UpperHalfPlane.I : ℂ) - circleCenter UpperHalfPlane.I u‖ =
            ‖(UpperHalfPlane.I : ℂ) - circleCenter UpperHalfPlane.I w‖ := by
          rw [← RCLike.sqrt_normSq_eq_norm, ← RCLike.sqrt_normSq_eq_norm]
          simpa only [RCLike.normSq_to_complex] using congrArg Real.sqrt hns_eq
        congr 1
        rw [hnorm_eq, UpperHalfPlane.coe_I]
        simp [hcc_eq]
      rw [hd1, hd2, hang] at h1
      exact h1
    · have h1 := hnorm hd_pos hpos
      rw [← hkA, ← hkB, (isometry_smul ℍ k).dist_eq, (isometry_smul ℍ k).dist_eq,
        interiorAngle_smul k hnc.ne_ab hnc.ne_ac] at h1
      exact h1
  -- Proof in normal form: `I`, `geodesicLine 1 d`, `z` with `d > 0`, `z.re > 0`
  intro d z hd hz
  set c := circleCenter UpperHalfPlane.I z
  set R2 := Complex.normSq ((UpperHalfPlane.I : ℂ) - c)
  have hR2_pos : 0 < R2 := Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h ↦ by
    simpa using congrArg Complex.im h)
  have hcos : Real.cos (interiorAngle UpperHalfPlane.I (geodesicLine 1 d) z) =
      c / Real.sqrt R2 := by
    rw [interiorAngle_I_geodesicLine_one hd hz, Real.cos_arccos]
    · rw [le_div_iff₀ (Real.sqrt_pos.mpr hR2_pos)]
      have h1 : c ^ 2 ≤ R2 := by
        simp only [R2, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_I,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; nlinarith
      have h2 : |c| ≤ Real.sqrt R2 := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
      linarith [neg_le_abs c, neg_abs_le c]
    · rw [div_le_one (Real.sqrt_pos.mpr hR2_pos)]
      have h1 : c ^ 2 ≤ R2 := by
        simp only [R2, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_I,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; nlinarith
      exact le_of_sq_le_sq (by rwa [Real.sq_sqrt hR2_pos.le]) (Real.sqrt_nonneg _)
  have hc_eq : c = (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.re) := by
    simp only [c, circleCenter_def, UpperHalfPlane.coe_I, UpperHalfPlane.I_re,
      sub_zero, Complex.normSq_apply, coe_re, coe_im, Complex.I_re, Complex.I_im]
    ring
  have hcosh_Iz : Real.cosh (dist UpperHalfPlane.I z) = (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_sub, neg_sq]
    field_simp [z.im_pos.ne']
    ring
  have hcosh_dz : Real.cosh (dist (geodesicLine 1 d) z) =
      (z.re ^ 2 + z.im ^ 2 + Real.exp (2 * d)) / (2 * Real.exp d * z.im) := by
    rw [UpperHalfPlane.cosh_dist']
    simp only [geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im, zero_sub, neg_sq]
    have h2d : Real.exp d ^ 2 = Real.exp (2 * d) := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2d]
    field_simp [z.im_pos.ne', (Real.exp_pos d).ne']
    ring
  have hsinh_Iz_sq : Real.sinh (dist UpperHalfPlane.I z) ^ 2 =
      ((z.re ^ 2 + z.im ^ 2 - 1) ^ 2 + 4 * z.re ^ 2) / (4 * z.im ^ 2) := by
    have h1 := Real.cosh_sq_sub_sinh_sq (dist UpperHalfPlane.I z)
    rw [hcosh_Iz] at h1
    have h2 : ((z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im)) ^ 2 - 1 =
        ((z.re ^ 2 + z.im ^ 2 - 1) ^ 2 + 4 * z.re ^ 2) / (4 * z.im ^ 2) := by
      field_simp [z.im_pos.ne']; ring
    linarith
  have hR2_eq : R2 = ((z.re ^ 2 + z.im ^ 2 - 1) ^ 2 + 4 * z.re ^ 2) / (4 * z.re ^ 2) := by
    have h1 : R2 = c ^ 2 + 1 := by
      simp only [R2, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_I,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [h1, hc_eq]
    field_simp [hz.ne']; ring
  have hsinh_prod : Real.sinh (dist UpperHalfPlane.I z) / Real.sqrt R2 = z.re / z.im := by
    have hlhs_nonneg : 0 ≤ Real.sinh (dist UpperHalfPlane.I z) / Real.sqrt R2 :=
      div_nonneg (Real.sinh_nonneg_iff.mpr dist_nonneg) (Real.sqrt_nonneg _)
    have hrhs_nonneg : 0 ≤ z.re / z.im := div_nonneg hz.le z.im_pos.le
    have hsq : (Real.sinh (dist UpperHalfPlane.I z) / Real.sqrt R2) ^ 2 = (z.re / z.im) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hR2_pos.le, hsinh_Iz_sq, hR2_eq]
      have hnum_pos : 0 < (z.re ^ 2 + z.im ^ 2 - 1) ^ 2 + 4 * z.re ^ 2 := by positivity
      field_simp [z.im_pos.ne', hz.ne', hnum_pos.ne']
    exact (sq_eq_sq₀ hlhs_nonneg hrhs_nonneg).mp hsq
  have hprod : Real.sinh (dist UpperHalfPlane.I z) *
      Real.cos (interiorAngle UpperHalfPlane.I (geodesicLine 1 d) z) =
      (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im) := by
    rw [hcos, mul_div_left_comm, mul_comm c, hsinh_prod, hc_eq]
    field_simp [hz.ne', z.im_pos.ne']
  rw [hcosh_dz, hcosh_Iz, mul_assoc (Real.sinh d), hprod, Real.cosh_eq, Real.sinh_eq]
  have he2d : Real.exp (2 * d) = Real.exp d * Real.exp d := by rw [← Real.exp_add]; ring_nf
  have hed : Real.exp (-d) = (Real.exp d)⁻¹ := Real.exp_neg d
  rw [he2d, hed]
  field_simp [z.im_pos.ne', (Real.exp_pos d).ne']
  ring

/-- **Hyperbolic Pythagorean Theorem**: in a hyperbolic right triangle `A B C` with right angle at
`C`, `cosh (dist A B) = cosh (dist C A) * cosh (dist C B)`. -/
theorem cosh_hypotenuse_right_triangle {A B C : ℍ} (h : IsRightTriangleH A B C) :
    Real.cosh (dist A B) = Real.cosh (dist C A) * Real.cosh (dist C B) := by
  have hlaw := cosh_dist_law_of_cosines h.nonCollinear.rotate.rotate
  rw [h.right_angle, Real.cos_pi_div_two, mul_zero, sub_zero] at hlaw
  exact hlaw

/-- Cosine of an acute angle in a hyperbolic right triangle:
`cos (interiorAngle B A C) = tanh (dist C B) / tanh (dist A B)`. -/
theorem cos_angle_right_triangle {A B C : ℍ} (h : IsRightTriangleH A B C) :
    Real.cos (interiorAngle B A C) = Real.tanh (dist C B) / Real.tanh (dist A B) := by
  have hpyth := cosh_hypotenuse_right_triangle h
  have hc_pos : 0 < dist A B := dist_pos.mpr h.nonCollinear.ne_ab
  have hb_pos : 0 < dist C B := dist_pos.mpr h.nonCollinear.ne_bc.symm
  have hshc : Real.sinh (dist A B) ≠ 0 := (Real.sinh_pos_iff.mpr hc_pos).ne'
  have hshb : Real.sinh (dist C B) ≠ 0 := (Real.sinh_pos_iff.mpr hb_pos).ne'
  have hchc : Real.cosh (dist A B) ≠ 0 := (Real.cosh_pos _).ne'
  have hchb : Real.cosh (dist C B) ≠ 0 := (Real.cosh_pos _).ne'
  have hlaw' : Real.cosh (dist C A) =
      Real.cosh (dist C B) * Real.cosh (dist A B) -
        Real.sinh (dist C B) * Real.sinh (dist A B) * Real.cos (interiorAngle B A C) := by
    have h0 := cosh_dist_law_of_cosines h.nonCollinear.rotate
    rw [dist_comm C A, dist_comm B C, dist_comm B A, interiorAngle_comm B A C, dist_comm A C] at h0
    exact h0
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hsqb := Real.cosh_sq_sub_sinh_sq (dist C B)
  have hcha : Real.cosh (dist C A) = Real.cosh (dist A B) / Real.cosh (dist C B) := by
    rw [eq_div_iff hchb]; linarith
  rw [hcha] at hlaw'
  field_simp [hshc, hshb, hchc, hchb] at hlaw' ⊢
  have hfac : Real.sinh (dist C B) *
      (Real.cosh (dist C B) * Real.sinh (dist A B) * Real.cos (interiorAngle B A C) -
        Real.cosh (dist A B) * Real.sinh (dist C B)) = 0 := by
    linear_combination hlaw' + Real.cosh (dist A B) * hsqb
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact absurd h0 hshb
  · linarith

/-- Sine of an acute angle in a hyperbolic right triangle:
`sin (interiorAngle B A C) = sinh (dist C A) / sinh (dist A B)`. -/
theorem sin_angle_right_triangle {A B C : ℍ} (h : IsRightTriangleH A B C) :
    Real.sin (interiorAngle B A C) = Real.sinh (dist C A) / Real.sinh (dist A B) := by
  have hcos := cos_angle_right_triangle h
  have hpyth := cosh_hypotenuse_right_triangle h
  have ha_pos : 0 < dist C A := dist_pos.mpr h.nonCollinear.ne_ac.symm
  have hc_pos : 0 < dist A B := dist_pos.mpr h.nonCollinear.ne_ab
  have hshc : 0 < Real.sinh (dist A B) := Real.sinh_pos_iff.mpr hc_pos
  have hsha : 0 < Real.sinh (dist C A) := Real.sinh_pos_iff.mpr ha_pos
  have hsin_nonneg : 0 ≤ Real.sin (interiorAngle B A C) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (interiorAngle_nonneg _ _ _) (interiorAngle_le_pi _ _ _)
  have hrhs_nonneg : 0 ≤ Real.sinh (dist C A) / Real.sinh (dist A B) :=
    div_nonneg hsha.le hshc.le
  have hsq : Real.sin (interiorAngle B A C) ^ 2 =
      (Real.sinh (dist C A) / Real.sinh (dist A B)) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (interiorAngle B A C)
    rw [hcos, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh] at hsc
    have hsqa := Real.cosh_sq_sub_sinh_sq (dist C A)
    have hsqb := Real.cosh_sq_sub_sinh_sq (dist C B)
    have hsqc := Real.cosh_sq_sub_sinh_sq (dist A B)
    have hchb : Real.cosh (dist C B) ≠ 0 := (Real.cosh_pos _).ne'
    have hchc : Real.cosh (dist A B) ≠ 0 := (Real.cosh_pos _).ne'
    have hshc' : Real.sinh (dist A B) ≠ 0 := hshc.ne'
    field_simp [hchb, hchc, hshc'] at hsc ⊢
    have hfac : Real.cosh (dist C B) ^ 2 *
        (Real.sin (interiorAngle B A C) ^ 2 * Real.sinh (dist A B) ^ 2 -
          Real.sinh (dist C A) ^ 2) = 0 := by
      rw [hpyth] at hsc hsqc
      linear_combination hsc + Real.cosh (dist C B) ^ 2 * hsqa +
        Real.cosh (dist C A) ^ 2 * Real.cosh (dist C B) ^ 2 * hsqb -
        Real.cosh (dist C B) ^ 2 * hsqc
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd h0 (pow_ne_zero 2 hchb)
    · linarith
  exact (sq_eq_sq₀ hsin_nonneg hrhs_nonneg).mp hsq

/-- **Lemma 3 (`lem:tangent-rule`, `main.tex:86-90`)**: In a hyperbolic right triangle `A B C` with
right angle at `C`, leg `x = dist C A` opposite `B`, and leg `y = dist C B` adjacent to `B`,
`tan (interiorAngle B A C) = tanh (dist C A) / sinh (dist C B)`. -/
theorem lemma_tangent_rule {A B C : ℍ} (h : IsRightTriangleH A B C) :
    Real.tan (interiorAngle B A C) = Real.tanh (dist C A) / Real.sinh (dist C B) := by
  rw [Real.tan_eq_sin_div_cos, sin_angle_right_triangle h, cos_angle_right_triangle h,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hpyth := cosh_hypotenuse_right_triangle h
  have hshb : Real.sinh (dist C B) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (dist_pos.mpr h.nonCollinear.ne_bc.symm)).ne'
  have hshc : Real.sinh (dist A B) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (dist_pos.mpr h.nonCollinear.ne_ab)).ne'
  have hcha : Real.cosh (dist C A) ≠ 0 := (Real.cosh_pos _).ne'
  have hchb : Real.cosh (dist C B) ≠ 0 := (Real.cosh_pos _).ne'
  have hchc : Real.cosh (dist A B) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hshb, hshc, hcha, hchb, hchc]
  rw [hpyth]; ring

/-- Symmetric form of `IsRightTriangleH` swapping the two acute vertices `A` and `B`. -/
theorem IsRightTriangleH.swap {A B C : ℍ} (h : IsRightTriangleH A B C) :
    IsRightTriangleH B A C :=
  isRightTriangleH_mk h.nonCollinear.swap_left (by rw [interiorAngle_comm]; exact h.right_angle)

/-- Both non-right angles of a hyperbolic right triangle are strictly acute (`< π / 2`). -/
theorem IsRightTriangleH.angle_lt_pi_div_two {A B C : ℍ} (h : IsRightTriangleH A B C) :
    interiorAngle B A C < π / 2 := by
  have hsum := interiorAngle_add_add_le_pi h.nonCollinear.ne_ab h.nonCollinear.notMem_range
  have hposA : 0 < interiorAngle A B C := interiorAngle_pos h.nonCollinear.notMem_range
  rw [h.right_angle, interiorAngle_comm B A C] at hsum
  linarith

/-! ### 5. Exact Right-Triangle Area Formula and Lemma 4 (`lem:right-area`) -/

/-- **Exact area formula for a hyperbolic right triangle**: if `A B C` has right angle at `C` with
legs `x = dist C A` and `y = dist C B`, then
`Area(triangle A B C) = 2 * arctan (tanh (x / 2) * tanh (y / 2))`. -/
theorem toReal_volume_right_triangle {A B C : ℍ} (h : IsRightTriangleH A B C) :
    (volume (triangle A B C)).toReal =
      2 * Real.arctan (Real.tanh (dist C A / 2) * Real.tanh (dist C B / 2)) := by
  set x := dist C A
  set y := dist C B
  set α := interiorAngle B A C
  set β := interiorAngle A B C
  have hx : 0 < x := dist_pos.mpr h.nonCollinear.ne_ac.symm
  have hy : 0 < y := dist_pos.mpr h.nonCollinear.ne_bc.symm
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [← interiorAngle_comm B A C]
    exact interiorAngle_pos h.nonCollinear.rotate.notMem_range
  have hβ_pos : 0 < β := interiorAngle_pos h.nonCollinear.notMem_range
  have hsum_le : α + β + π / 2 ≤ π := by
    have h0 := interiorAngle_add_add_le_pi h.nonCollinear.ne_ab h.nonCollinear.notMem_range
    rw [h.right_angle, interiorAngle_comm B A C] at h0
    linarith
  have hΔ_eq : (volume (triangle A B C)).toReal = π / 2 - (α + β) := by
    rw [volume_triangle h.nonCollinear.ne_ab h.nonCollinear.notMem_range, h.right_angle,
      interiorAngle_comm B A C, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hΔ_eq]
  set Δ := π / 2 - (α + β)
  set u := Real.tanh (x / 2)
  set v := Real.tanh (y / 2)
  have hu0 : 0 < u := by
    dsimp only [u]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (half_pos hx)) (Real.cosh_pos _)
  have hv0 : 0 < v := by
    dsimp only [v]; rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (half_pos hy)) (Real.cosh_pos _)
  have hu1 : u < 1 := by
    dsimp only [u]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    exact Real.sinh_lt_cosh _
  have hv1 : v < 1 := by
    dsimp only [v]; rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    exact Real.sinh_lt_cosh _
  have huv0 : 0 < u * v := mul_pos hu0 hv0
  have huv1 : u * v < 1 := by nlinarith
  -- Compute `tan α` and `tan β` in terms of `u = tanh (x/2)` and `v = tanh (y/2)`
  have hsh_half : ∀ t : ℝ, Real.sinh t = 2 * Real.tanh (t / 2) / (1 - Real.tanh (t / 2) ^ 2) := by
    intro t
    have h1 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      have := Real.sinh_two_mul (t / 2); ring_nf at this ⊢; exact this
    have hsq := Real.cosh_sq_sub_sinh_sq (t / 2)
    have hch : Real.cosh (t / 2) ≠ 0 := (Real.cosh_pos _).ne'
    rw [h1, Real.tanh_eq_sinh_div_cosh]
    have hden : 1 - (Real.sinh (t / 2) / Real.cosh (t / 2)) ^ 2 ≠ 0 := by
      have : (Real.sinh (t / 2) / Real.cosh (t / 2)) ^ 2 < 1 := by
        rw [div_pow, div_lt_one (by positivity [Real.cosh_pos (t / 2)])]
        nlinarith [Real.sinh_lt_cosh (t / 2), Real.cosh_pos (t / 2), hsq]
      linarith
    field_simp [hch, hden]
    linear_combination Real.sinh (t / 2) * hsq
  have hth_half :
      ∀ t : ℝ, Real.tanh t = 2 * Real.tanh (t / 2) / (1 + Real.tanh (t / 2) ^ 2) := by
    intro t
    have h1 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      have := Real.sinh_two_mul (t / 2); ring_nf at this ⊢; exact this
    have h2 : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
      have := Real.cosh_two_mul (t / 2)
      have hsq := Real.cosh_sq_sub_sinh_sq (t / 2)
      ring_nf at this ⊢; linarith
    have hch : Real.cosh (t / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hcht : Real.cosh t ≠ 0 := (Real.cosh_pos _).ne'
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, h1, h2]
    have hden : 1 + (Real.sinh (t / 2) / Real.cosh (t / 2)) ^ 2 ≠ 0 := by positivity
    field_simp [hch, hcht, hden]
  have htanα : Real.tan α = u * (1 - v ^ 2) / (v * (1 + u ^ 2)) := by
    dsimp only [α]
    rw [lemma_tangent_rule h, show dist C A = x from rfl, show dist C B = y from rfl,
      hth_half x, hsh_half y, show Real.tanh (x / 2) = u from rfl,
      show Real.tanh (y / 2) = v from rfl]
    have h1v : 1 - v ^ 2 ≠ 0 := by nlinarith
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp [hu0.ne', hv0.ne', h1v, h1u]
  have htanβ : Real.tan β = v * (1 - u ^ 2) / (u * (1 + v ^ 2)) := by
    have h' := lemma_tangent_rule h.swap
    dsimp only [β]
    rw [h', show dist C A = x from rfl, show dist C B = y from rfl,
      hth_half y, hsh_half x, show Real.tanh (x / 2) = u from rfl,
      show Real.tanh (y / 2) = v from rfl]
    have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith
    have h1v : 1 + v ^ 2 ≠ 0 := by positivity
    field_simp [hu0.ne', hv0.ne', h1u, h1v]
  -- Compute `tan Δ = 2 * u * v / (1 - (u * v)^2) = tan (2 * arctan (u * v))`!
  have hα_lt : α < π / 2 := h.angle_lt_pi_div_two
  have hβ_lt : β < π / 2 := h.swap.angle_lt_pi_div_two
  have hcosα : Real.cos α ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩).ne'
  have hcosβ : Real.cos β ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ_lt⟩).ne'
  have htanΔ : Real.tan Δ = 2 * (u * v) / (1 - (u * v) ^ 2) := by
    have hsin_add : Real.sin (α + β) = Real.cos α * Real.cos β * (Real.tan α + Real.tan β) := by
      rw [Real.sin_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      field_simp [hcosα, hcosβ]
    have hcos_add :
        Real.cos (α + β) = Real.cos α * Real.cos β * (1 - Real.tan α * Real.tan β) := by
      rw [Real.cos_add, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      field_simp [hcosα, hcosβ]
    have htan_eq : Real.tan Δ = Real.cos (α + β) / Real.sin (α + β) := by
      simp only [Δ, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    rw [htan_eq, hcos_add, hsin_add,
      mul_div_mul_left _ _ (mul_ne_zero hcosα hcosβ), htanα, htanβ]
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    have h1v : 1 + v ^ 2 ≠ 0 := by positivity
    have h1uv : 1 - (u * v) ^ 2 ≠ 0 := by nlinarith
    have hu2v2 : u ^ 2 + v ^ 2 ≠ 0 := by positivity
    have hnum_eq : 1 - u * (1 - v ^ 2) / (v * (1 + u ^ 2)) * (v * (1 - u ^ 2) / (u * (1 + v ^ 2))) =
        2 * (u ^ 2 + v ^ 2) / ((1 + u ^ 2) * (1 + v ^ 2)) := by
      field_simp [hu0.ne', hv0.ne', h1u, h1v]; ring
    have hden_eq : u * (1 - v ^ 2) / (v * (1 + u ^ 2)) + v * (1 - u ^ 2) / (u * (1 + v ^ 2)) =
        (u ^ 2 + v ^ 2) * (1 - (u * v) ^ 2) / (u * v * (1 + u ^ 2) * (1 + v ^ 2)) := by
      field_simp [hu0.ne', hv0.ne', h1u, h1v]; ring
    rw [hnum_eq, hden_eq]
    field_simp [hu0.ne', hv0.ne', h1u, h1v, h1uv, hu2v2]
  set θ := 2 * Real.arctan (u * v)
  have hθ_pos : 0 < θ := mul_pos two_pos (Real.arctan_pos.mpr huv0)
  have hθ_lt : θ < π / 2 := by
    have h1 : Real.arctan (u * v) < Real.arctan 1 := Real.arctan_strictMono huv1
    rw [Real.arctan_one] at h1
    linarith
  have htanθ : Real.tan θ = 2 * (u * v) / (1 - (u * v) ^ 2) := by
    simp only [θ]
    have hcos_a : Real.cos (Real.arctan (u * v)) ≠ 0 := (Real.cos_arctan_pos _).ne'
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul]
    have h1 : Real.sin (Real.arctan (u * v)) = Real.tan (Real.arctan (u * v)) *
        Real.cos (Real.arctan (u * v)) := by
      rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos_a]
    rw [h1, Real.tan_arctan]
    have hcos_sq : Real.cos (Real.arctan (u * v)) ^ 2 = 1 / (1 + (u * v) ^ 2) := by
      rw [Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hden : 1 - (u * v) ^ 2 ≠ 0 := by nlinarith
    have h1p : 1 + (u * v) ^ 2 ≠ 0 := by positivity
    have hnum :
        2 * (u * v * Real.cos (Real.arctan (u * v))) * Real.cos (Real.arctan (u * v)) =
          2 * (u * v) * Real.cos (Real.arctan (u * v)) ^ 2 := by ring
    rw [hnum, hcos_sq]
    field_simp [hden, h1p]
    ring
  have hΔ_pos : 0 < Δ := by
    by_contra hle; push Not at hle
    have hΔ0 : Δ = 0 := le_antisymm hle (by dsimp only [Δ]; linarith [hsum_le])
    rw [hΔ0, Real.tan_zero] at htanΔ
    have hpos : 0 < 2 * (u * v) / (1 - (u * v) ^ 2) :=
      div_pos (by positivity) (by nlinarith)
    linarith
  have hΔ_lt : Δ < π / 2 := by dsimp only [Δ]; linarith [hα_pos, hβ_pos]
  exact Real.strictMonoOn_tan.injOn
    ⟨by linarith, hΔ_lt⟩ ⟨by linarith, hθ_lt⟩ (htanΔ.trans htanθ.symm)

/-- Elementary lower bound `tanh t ≥ (1/2) * t` for `0 ≤ t ≤ 1`. -/
theorem half_mul_le_tanh {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t / 2 ≤ Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (Real.cosh_pos t), Real.sinh_eq, Real.cosh_eq]
  -- Need `t * (e^t + e^{-t}) ≤ 2 * (e^t - e^{-t})`, i.e. `(2 + t) * e^{-t} ≤ (2 - t) * e^t`,
  -- i.e. `2 + t ≤ (2 - t) * e^{2t}`. Since `e^{2t} ≥ 1 + 2t + 2t²`, check:
  -- `(2 - t) * (1 + 2t + 2t²) - (2 + t) = 2t + 2t² - 2t³ = 2t(1 + t - t²) ≥ 0` on `[0, 1]`!
  have hexp : 1 + 2 * t + 2 * t ^ 2 ≤ Real.exp (2 * t) := by
    have h := Real.sum_le_exp_of_nonneg (x := 2 * t) (by linarith) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hmul : 2 + t ≤ (2 - t) * Real.exp (2 * t) := by
    have hpoly : 2 + t ≤ (2 - t) * (1 + 2 * t + 2 * t ^ 2) := by nlinarith
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hmul' := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-t)).le
  have he1 : Real.exp (2 * t) * Real.exp (-t) = Real.exp t := by
    rw [← Real.exp_add]; congr 1; ring
  rw [mul_assoc, he1] at hmul'
  linarith

/-- Elementary upper bound `tanh t ≤ t` for `0 ≤ t`. -/
theorem tanh_le_self {t : ℝ} (ht0 : 0 ≤ t) : Real.tanh t ≤ t := by
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos t), Real.sinh_eq, Real.cosh_eq]
  -- `f(t) = t * cosh t - sinh t` satisfies `f(0) = 0` and `f'(t) = t * sinh t ≥ 0`.
  have hf : MonotoneOn (fun s ↦ s * Real.cosh s - Real.sinh s) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro s hs
      have hd : HasDerivAt (fun x ↦ x * Real.cosh x - Real.sinh x) (s * Real.sinh s) s := by
        have h1 : HasDerivAt (fun x ↦ x * Real.cosh x) (1 * Real.cosh s + s * Real.sinh s) s :=
          (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
        simpa using h1.fun_sub (Real.hasDerivAt_sinh s)
      rw [hd.deriv]
      rw [interior_Ici] at hs
      exact mul_nonneg hs.le (Real.sinh_nonneg_iff.mpr hs.le)
  have h0 : 0 ≤ t * Real.cosh t - Real.sinh t := by
    simpa using hf (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht0 ht0
  rw [Real.sinh_eq, Real.cosh_eq] at h0
  linarith

/-- Elementary lower bound `arctan s ≥ s / 2` for `0 ≤ s ≤ 1`. -/
theorem half_mul_le_arctan {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : s / 2 ≤ Real.arctan s := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u ↦ Real.arctan u - u / 2) (1 / (1 + x ^ 2) - 1 / 2) x :=
    fun x ↦ (Real.hasDerivAt_arctan x).fun_sub ((hasDerivAt_id x).div_const 2)
  have hf : MonotoneOn (fun x ↦ Real.arctan x - x / 2) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt).continuousOn
    · exact fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x).deriv, sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hx.1, hx.2]
  have h0 : 0 ≤ Real.arctan s - s / 2 := by
    simpa using hf ⟨le_rfl, zero_le_one⟩ ⟨hs0, hs1⟩ hs0
  linarith

/-- Elementary upper bound `arctan s ≤ s` for `0 ≤ s`. -/
theorem arctan_le_self {s : ℝ} (hs0 : 0 ≤ s) : Real.arctan s ≤ s := by
  have hd : ∀ x : ℝ, HasDerivAt (fun u ↦ u - Real.arctan u) (1 - 1 / (1 + x ^ 2)) x :=
    fun x ↦ (hasDerivAt_id x).fun_sub (Real.hasDerivAt_arctan x)
  have hf : MonotoneOn (fun x ↦ x - Real.arctan x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt).continuousOn
    · exact fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv, sub_nonneg, div_le_one (by positivity)]
      nlinarith
  have h0 : 0 ≤ s - Real.arctan s := by
    simpa using hf (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hs0 hs0
  linarith

/-- `Real.tanh` is monotone on `ℝ`. -/
private theorem monotone_tanh : Monotone Real.tanh := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  have hd : ∀ t : ℝ, HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := fun t ↦ by
    rw [hfun]
    have h1 := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
    have heq : (Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) /
        Real.cosh t ^ 2 = (Real.cosh t ^ 2)⁻¹ := by
      have := Real.cosh_sq_sub_sinh_sq t
      field_simp [(Real.cosh_pos t).ne']; linarith
    rwa [heq] at h1
  exact monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ by rw [(hd t).deriv]; positivity)

/-- General lower bound for a hyperbolic right triangle with arbitrary legs `x, y > 0`:
`Area ≥ (1 / 16) * min 1 x * min 1 y`. -/
theorem right_triangle_area_ge_min_one {A B C : ℍ} (h : IsRightTriangleH A B C) :
    (1 / 16 : ℝ) * min 1 (dist C A) * min 1 (dist C B) ≤ (volume (triangle A B C)).toReal := by
  rw [toReal_volume_right_triangle h]
  set x' := min 1 (dist C A)
  set y' := min 1 (dist C B)
  have hx'0 : 0 ≤ x' := le_min zero_le_one dist_nonneg
  have hy'0 : 0 ≤ y' := le_min zero_le_one dist_nonneg
  have hx'1 : x' ≤ 1 := min_le_left _ _
  have hy'1 : y' ≤ 1 := min_le_left _ _
  have hth_x : x' / 4 ≤ Real.tanh (dist C A / 2) := by
    calc x' / 4 = (x' / 2) / 2 := by ring
      _ ≤ Real.tanh (x' / 2) := half_mul_le_tanh (by linarith) (by linarith)
      _ ≤ Real.tanh (dist C A / 2) :=
        monotone_tanh (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hth_y : y' / 4 ≤ Real.tanh (dist C B / 2) := by
    calc y' / 4 = (y' / 2) / 2 := by ring
      _ ≤ Real.tanh (y' / 2) := half_mul_le_tanh (by linarith) (by linarith)
      _ ≤ Real.tanh (dist C B / 2) :=
        monotone_tanh (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hprod_le1 : Real.tanh (dist C A / 2) * Real.tanh (dist C B / 2) ≤ 1 := by
    have h1 : Real.tanh (dist C A / 2) ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos _)]
      exact (Real.sinh_lt_cosh _).le
    have h2 : Real.tanh (dist C B / 2) ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos _)]
      exact (Real.sinh_lt_cosh _).le
    have h10 : 0 ≤ Real.tanh (dist C A / 2) := by linarith
    have h20 : 0 ≤ Real.tanh (dist C B / 2) := by linarith
    nlinarith
  have hprod_ge : x' * y' / 16 ≤ Real.tanh (dist C A / 2) * Real.tanh (dist C B / 2) := by
    have h := mul_le_mul hth_x hth_y (by positivity) (by linarith)
    linarith
  have harc := half_mul_le_arctan (by positivity : 0 ≤ x' * y' / 16) (by nlinarith)
  have hmono_arc : Real.arctan (x' * y' / 16) ≤
      Real.arctan (Real.tanh (dist C A / 2) * Real.tanh (dist C B / 2)) :=
    Real.arctan_strictMono.monotone hprod_ge
  linarith

/-- **Lemma 4 (`lem:right-area`, `main.tex:96-99`)**: A hyperbolic right triangle with leg lengths
`x ≤ y ≤ 1` has hyperbolic area `Θ(x y)` (explicitly `(1 / 16) * x * y ≤ Area ≤ (1 / 2) * x * y`).
-/
theorem lemma_right_area {A B C : ℍ} (h : IsRightTriangleH A B C)
    (hxy : dist C A ≤ dist C B) (hy1 : dist C B ≤ 1) :
    (1 / 16 : ℝ) * (dist C A * dist C B) ≤ (volume (triangle A B C)).toReal ∧
      (volume (triangle A B C)).toReal ≤ (1 / 2 : ℝ) * (dist C A * dist C B) := by
  have hx1 : dist C A ≤ 1 := hxy.trans hy1
  constructor
  · have hge := right_triangle_area_ge_min_one h
    rw [min_eq_right hx1, min_eq_right hy1] at hge
    linarith
  · rw [toReal_volume_right_triangle h]
    have h1 : Real.tanh (dist C A / 2) ≤ dist C A / 2 := tanh_le_self (by positivity)
    have h2 : Real.tanh (dist C B / 2) ≤ dist C B / 2 := tanh_le_self (by positivity)
    have ht1 : 0 ≤ Real.tanh (dist C A / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))
        (Real.cosh_pos _).le
    have ht2 : 0 ≤ Real.tanh (dist C B / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity))
        (Real.cosh_pos _).le
    have hprod : Real.tanh (dist C A / 2) * Real.tanh (dist C B / 2) ≤
        (dist C A / 2) * (dist C B / 2) := mul_le_mul h1 h2 ht2 (by positivity)
    have harc := arctan_le_self (mul_nonneg ht1 ht2)
    linarith

/-! ### 6. Lemma 5 (`lem:height-to-area`) and Base-Height Area Lower Bound -/

/-- In a non-collinear hyperbolic triangle `A B C` whose longest side is `B C`
(`dist A B ≤ dist B C` and `dist A C ≤ dist B C`), the orthogonal foot of `A` on the geodesic line
through `B` and `C` lies strictly inside `geodesicSegment B C`, yielding two right triangles
contained in `triangle A B C`. -/
theorem exists_foot_on_longest_side {A B C : ℍ} (hnc : NonCollinearH A B C)
    (hAB : dist A B ≤ dist B C) (hAC : dist A C ≤ dist B C) :
    ∃ F ∈ openGeodesicSegment B C,
      dist B F + dist F C = dist B C ∧
      IsRightTriangleH A B F ∧
      IsRightTriangleH A C F ∧
      triangle A B F ⊆ triangle A B C ∧
      triangle A C F ⊆ triangle A B C := by
  set g := geodesicBetween B C
  have hBC : B ≠ C := hnc.ne_bc
  have hA_off : A ∉ Set.range (geodesicLine g) := hnc.rotate.notMem_range
  obtain ⟨t₀, _, hmin, hperp⟩ := exists_foot_geodesicLine g A
  set F := geodesicLine g t₀
  have h0 : geodesicLine g 0 = B := geodesicLine_geodesicBetween_zero B C
  have hd : geodesicLine g (dist B C) = C := geodesicLine_geodesicBetween_dist B C
  -- Show `0 < t₀` and `t₀ < dist B C` using acute angles at `B` and `C` (via Law of Cosines!)
  have hangleB : interiorAngle B C A < π / 2 := by
    have hlaw := cosh_dist_law_of_cosines hnc.rotate
    have hcos_pos : 0 < Real.cos (interiorAngle B C A) := by
      have hch_lt : Real.cosh (dist C A) < Real.cosh (dist B C) * Real.cosh (dist B A) := by
        have hle : Real.cosh (dist C A) ≤ Real.cosh (dist B C) := by
          rw [dist_comm C A]
          exact cosh_le_cosh_of_nonneg dist_nonneg hAC
        have hgt1 : 1 < Real.cosh (dist B A) := by
          have : 0 < dist B A := dist_pos.mpr hnc.ne_ab.symm
          exact Real.one_lt_cosh.mpr this.ne'
        nlinarith [Real.cosh_pos (dist B C)]
      have hsh_pos : 0 < Real.sinh (dist B C) * Real.sinh (dist B A) :=
        mul_pos (Real.sinh_pos_iff.mpr (dist_pos.mpr hBC))
          (Real.sinh_pos_iff.mpr (dist_pos.mpr hnc.ne_ab.symm))
      nlinarith [hlaw]
    by_contra hge; push Not at hge
    have : Real.cos (interiorAngle B C A) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (by linarith [interiorAngle_le_pi B C A, Real.pi_pos])
    linarith
  have hangleC : interiorAngle C B A < π / 2 := by
    have hlaw := cosh_dist_law_of_cosines hnc.rotate.swap_left
    have hcos_pos : 0 < Real.cos (interiorAngle C B A) := by
      have hch_lt : Real.cosh (dist B A) < Real.cosh (dist C B) * Real.cosh (dist C A) := by
        have hle : Real.cosh (dist B A) ≤ Real.cosh (dist C B) := by
          rw [dist_comm B A, dist_comm C B]
          exact cosh_le_cosh_of_nonneg dist_nonneg hAB
        have hgt1 : 1 < Real.cosh (dist C A) :=
          Real.one_lt_cosh.mpr (dist_pos.mpr hnc.ne_ac.symm).ne'
        nlinarith [Real.cosh_pos (dist C B)]
      have hsh_pos : 0 < Real.sinh (dist C B) * Real.sinh (dist C A) :=
        mul_pos (Real.sinh_pos_iff.mpr (dist_pos.mpr hBC.symm))
          (Real.sinh_pos_iff.mpr (dist_pos.mpr hnc.ne_ac.symm))
      nlinarith [hlaw]
    by_contra hge; push Not at hge
    have : Real.cos (interiorAngle C B A) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (by linarith [interiorAngle_le_pi C B A, Real.pi_pos])
    linarith
  have ht0_pos : 0 < t₀ := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hneg
    · have hFB : F = B := h0
      have h90 := hperp hA_off (dist B C) (dist_pos.mpr hBC).ne'
      rw [hFB, hd, interiorAngle_comm] at h90
      linarith
    · -- `t₀ < 0 < dist B C`, so `B` lies between `F` and `C` on `geodesicLine g`!
      have hFB : F ≠ B := fun heq ↦ hneg.ne (geodesicLine_injective g (heq.trans h0.symm))
      have hnc_ABF : NonCollinearH A B F := by
        have hnc_BFA : NonCollinearH B F A := by
          refine nonCollinearH_mk hFB.symm fun hA ↦ hA_off ?_
          have heq := range_geodesicLine_eq_of_mem hFB.symm
            (mem_range_geodesicLine_geodesicBetween_left B F)
            (mem_range_geodesicLine_geodesicBetween_right B F)
            ⟨0, h0⟩ ⟨t₀, rfl⟩
          rwa [← heq]
        exact hnc_BFA.rotate.rotate
      have hrt : IsRightTriangleH A B F :=
        isRightTriangleH_mk hnc_ABF (by rw [← h0]; exact hperp hA_off 0 hneg.ne')
      have hBFA_lt : interiorAngle B A F < π / 2 := hrt.angle_lt_pi_div_two
      have hgb_BF : geodesicBetween B F = g * TauCeti.pslS := by
        have h1 : B = geodesicLine g 0 := h0.symm
        have h2 : F = geodesicLine g t₀ := rfl
        have hne_t0 : geodesicLine g t₀ ≠ geodesicLine g 0 := by rwa [← h1, ← h2]
        rw [h1, h2, geodesicBetween_swap hne_t0, geodesicBetween_geodesicLine_of_lt g hneg]
        have hd0 : dist (geodesicLine g t₀) (geodesicLine g 0) = -t₀ := by
          rw [dist_geodesicLine, sub_zero, abs_of_neg hneg]
        rw [hd0, ← Matrix.SpecialLinearGroup.dilation_inv, QuotientGroup.mk_inv,
          mul_assoc g, mul_inv_cancel, mul_one]
      have hsupp : interiorAngle B A F + interiorAngle B C A = π := by
        rw [interiorAngle_def, interiorAngle_def, hgb_BF,
          geodesicAngle_comm (geodesicBetween B A), geodesicAngle_mul_pslS_left,
          geodesicAngle_comm (geodesicBetween B C)]
        ring
      linarith
  have ht0_lt : t₀ < dist B C := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hFC : F = C := by rw [heq] at hd; exact hd
      have h90 := hperp hA_off 0 (by linarith [dist_pos.mpr hBC])
      rw [hFC, h0, interiorAngle_comm] at h90
      linarith
    · have hFC : F ≠ C := fun heq ↦ hgt.ne' (geodesicLine_injective g (heq.trans hd.symm))
      have hnc_ACF : NonCollinearH A C F := by
        have hnc_CFA : NonCollinearH C F A := by
          refine nonCollinearH_mk hFC.symm fun hA ↦ hA_off ?_
          have heq := range_geodesicLine_eq_of_mem hFC.symm
            (mem_range_geodesicLine_geodesicBetween_left C F)
            (mem_range_geodesicLine_geodesicBetween_right C F)
            ⟨dist B C, hd⟩ ⟨t₀, rfl⟩
          rwa [← heq]
        exact hnc_CFA.rotate.rotate
      have hrt : IsRightTriangleH A C F :=
        isRightTriangleH_mk hnc_ACF (by rw [← hd]; exact hperp hA_off (dist B C) hgt.ne)
      have hCFA_lt : interiorAngle C A F < π / 2 := hrt.angle_lt_pi_div_two
      have hgb_CB : geodesicBetween C B = g * ↑(Matrix.SpecialLinearGroup.dilation (dist B C)) *
          TauCeti.pslS := geodesicBetween_swap hBC
      have hgb_CF : geodesicBetween C F = g * ↑(Matrix.SpecialLinearGroup.dilation (dist B C)) := by
        have h := geodesicBetween_geodesicLine_of_lt g hgt
        rwa [hd] at h
      have hsupp : interiorAngle C A F + interiorAngle C B A = π := by
        rw [interiorAngle_def, interiorAngle_def, hgb_CB, hgb_CF,
          geodesicAngle_comm (geodesicBetween C A), geodesicAngle_mul_pslS_left,
          geodesicAngle_comm]
        ring
      linarith
  have hFB : F ≠ B := fun heq ↦ ht0_pos.ne' (geodesicLine_injective g (heq.trans h0.symm))
  have hFC : F ≠ C := fun heq ↦ ht0_lt.ne (geodesicLine_injective g (heq.trans hd.symm))
  have hF_mem : F ∈ openGeodesicSegment B C :=
    mem_openGeodesicSegment_iff.mpr
      ⟨(mem_geodesicSegment_iff B C F).mpr ⟨t₀, ⟨ht0_pos.le, ht0_lt.le⟩, rfl⟩, hFB, hFC⟩
  have hdist_sum : dist B F + dist F C = dist B C := by
    rw [← h0, ← hd]
    simp only [F, dist_geodesicLine, zero_sub, abs_neg, abs_of_pos ht0_pos,
      abs_of_neg (sub_neg.mpr ht0_lt), neg_sub, abs_of_pos (dist_pos.mpr hBC)]
    ring
  have hnc_ABF : NonCollinearH A B F := by
    have hnc_BFA : NonCollinearH B F A := by
      refine nonCollinearH_mk hFB.symm fun hA ↦ hA_off ?_
      have heq := range_geodesicLine_eq_of_mem hFB.symm
        (mem_range_geodesicLine_geodesicBetween_left B F)
        (mem_range_geodesicLine_geodesicBetween_right B F)
        ⟨0, h0⟩ ⟨t₀, rfl⟩
      rwa [← heq]
    exact hnc_BFA.rotate.rotate
  have hnc_ACF : NonCollinearH A C F := by
    have hnc_CFA : NonCollinearH C F A := by
      refine nonCollinearH_mk hFC.symm fun hA ↦ hA_off ?_
      have heq := range_geodesicLine_eq_of_mem hFC.symm
        (mem_range_geodesicLine_geodesicBetween_left C F)
        (mem_range_geodesicLine_geodesicBetween_right C F)
        ⟨dist B C, hd⟩ ⟨t₀, rfl⟩
      rwa [← heq]
    exact hnc_CFA.rotate.rotate
  have hrtB : IsRightTriangleH A B F :=
    isRightTriangleH_mk hnc_ABF (by rw [← h0]; exact hperp hA_off 0 ht0_pos.ne)
  have hrtC : IsRightTriangleH A C F :=
    isRightTriangleH_mk hnc_ACF (by rw [← hd]; exact hperp hA_off (dist B C) ht0_lt.ne')
  have hA_tri : A ∈ triangle A B C := left_mem_triangle A B C
  have hB_tri : B ∈ triangle A B C := by
    rw [← triangle_rotate A B C]; exact left_mem_triangle B C A
  have hC_tri : C ∈ triangle A B C := by
    rw [← triangle_rotate A B C, ← triangle_rotate B C A]; exact left_mem_triangle C A B
  have hF_tri : F ∈ triangle A B C :=
    geodesicSegment_subset_triangle hB_tri hC_tri (mem_openGeodesicSegment_iff.mp hF_mem).1
  have hsub_tri : ∀ {X Y Z : ℍ}, NonCollinearH X Y Z →
      X ∈ triangle A B C → Y ∈ triangle A B C → Z ∈ triangle A B C →
      triangle X Y Z ⊆ triangle A B C := by
    intro X Y Z hnc' hX hY hZ u hu
    have hcv : Convex ℝ (parabolaMap '' triangle A B C) := by
      rw [parabolaMap_image_triangle hnc]; exact convex_convexHull ℝ _
    have hp : parabolaMap u ∈ parabolaMap '' triangle A B C := by
      have hu' : parabolaMap u ∈
          convexHull ℝ ({parabolaMap X, parabolaMap Y, parabolaMap Z} : Set ℂ) := by
        rw [← parabolaMap_image_triangle hnc']; exact ⟨u, hu, rfl⟩
      refine convexHull_min ?_ hcv hu'
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨X, hX, rfl⟩
      · exact ⟨Y, hY, rfl⟩
      · exact ⟨Z, hZ, rfl⟩
    rcases hp with ⟨u', hu', heq⟩
    rwa [← parabolaMap_injective heq]
  exact ⟨F, hF_mem, hdist_sum, hrtB, hrtC,
    hsub_tri hnc_ABF hA_tri hB_tri hF_tri, hsub_tri hnc_ACF hA_tri hC_tri hF_tri⟩

/-- **Base-height area lower bound** (used in Theorem 2 Case 1 and Lemma 5): if `B C` is a longest
side of a non-collinear hyperbolic triangle `A B C` with `L = dist B C` and
`h = infDist A (geodesicSegment B C)`, then
`(1 / 32) * min 1 L * min 1 h ≤ (volume (triangle A B C)).toReal`. -/
theorem triangle_area_ge_base_mul_height {A B C : ℍ} (hnc : NonCollinearH A B C)
    (hAB : dist A B ≤ dist B C) (hAC : dist A C ≤ dist B C) :
    (1 / 32 : ℝ) * min 1 (dist B C) * min 1 (Metric.infDist A (geodesicSegment B C)) ≤
      (volume (triangle A B C)).toReal := by
  obtain ⟨F, hF, hsum, hrtB, hrtC, hsubB, hsubC⟩ :=
    exists_foot_on_longest_side hnc hAB hAC
  have hAF : Metric.infDist A (geodesicSegment B C) ≤ dist F A := by
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem (mem_openGeodesicSegment_iff.mp hF).1
  have hfin : volume (triangle A B C) ≠ ⊤ := by
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lemma_max_triangle_area hnc)
  have hmax_leg : dist B C / 2 ≤ dist F B ∨ dist B C / 2 ≤ dist F C := by
    rw [dist_comm F B]
    rcases le_total (dist B F) (dist F C) with hle | hle
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have hhalf_min : ∀ L : ℝ, 0 ≤ L → min 1 L / 2 ≤ min 1 (L / 2) := by
    intro L hL
    apply le_min
    · linarith [min_le_left (1 : ℝ) L]
    · linarith [min_le_right (1 : ℝ) L]
  rcases hmax_leg with hFB | hFC
  · have hvol : (volume (triangle A B F)).toReal ≤ (volume (triangle A B C)).toReal :=
      ENNReal.toReal_mono hfin (measure_mono hsubB)
    have hrt := right_triangle_area_ge_min_one hrtB
    have h1 : min 1 (Metric.infDist A (geodesicSegment B C)) ≤ min 1 (dist F A) :=
      min_le_min_left 1 hAF
    have h2 : min 1 (dist B C) / 2 ≤ min 1 (dist F B) :=
      (hhalf_min (dist B C) dist_nonneg).trans (min_le_min_left 1 hFB)
    have h0a : 0 ≤ min 1 (Metric.infDist A (geodesicSegment B C)) :=
      le_min zero_le_one Metric.infDist_nonneg
    have h0b : 0 ≤ min 1 (dist B C) := le_min zero_le_one dist_nonneg
    have h0f : 0 ≤ min 1 (dist F A) := le_min zero_le_one dist_nonneg
    nlinarith [hvol, hrt, h1, h2]
  · have hvol : (volume (triangle A C F)).toReal ≤ (volume (triangle A B C)).toReal :=
      ENNReal.toReal_mono hfin (measure_mono hsubC)
    have hrt := right_triangle_area_ge_min_one hrtC
    have h1 : min 1 (Metric.infDist A (geodesicSegment B C)) ≤ min 1 (dist F A) :=
      min_le_min_left 1 hAF
    have h2 : min 1 (dist B C) / 2 ≤ min 1 (dist F C) :=
      (hhalf_min (dist B C) dist_nonneg).trans (min_le_min_left 1 hFC)
    have h0a : 0 ≤ min 1 (Metric.infDist A (geodesicSegment B C)) :=
      le_min zero_le_one Metric.infDist_nonneg
    have h0b : 0 ≤ min 1 (dist B C) := le_min zero_le_one dist_nonneg
    have h0f : 0 ≤ min 1 (dist F A) := le_min zero_le_one dist_nonneg
    nlinarith [hvol, hrt, h1, h2]

/-- **Lemma 5 (`lem:height-to-area`, `main.tex:105-108`)**: Let `h = triangleHeight A B C` be the
minimum distance from any vertex of a nondegenerate hyperbolic triangle `A B C` to the opposite
edge. Then `Area(triangle A B C) ≥ (1 / 32) * min 1 (h ^ 2)` (i.e. `Ω(min(1, h^2))`). -/
theorem lemma_height_to_area {A B C : ℍ} (hnc : NonCollinearH A B C) :
    (1 / 32 : ℝ) * min 1 (triangleHeight A B C ^ 2) ≤ (volume (triangle A B C)).toReal := by
  -- WLOG let the longest side be `BC` (otherwise cyclically rotate!)
  suffices hlongest : ∀ {X Y Z : ℍ}, NonCollinearH X Y Z →
      dist X Y ≤ dist Y Z → dist X Z ≤ dist Y Z →
      (1 / 32 : ℝ) * min 1 (triangleHeight X Y Z ^ 2) ≤ (volume (triangle X Y Z)).toReal by
    by_cases h1 : dist A B ≤ dist B C ∧ dist A C ≤ dist B C
    · exact hlongest hnc h1.1 h1.2
    · by_cases h2 : dist B C ≤ dist C A ∧ dist B A ≤ dist C A
      · rw [← triangle_rotate A B C, ← triangleHeight_rotate A B C]
        exact hlongest hnc.rotate h2.1 h2.2
      · rw [← triangle_rotate A B C, ← triangle_rotate B C A,
          ← triangleHeight_rotate A B C, ← triangleHeight_rotate B C A]
        have h3a : dist C A ≤ dist A B := by
          rw [dist_comm A C] at h1; rw [dist_comm B A] at h2
          by_contra hlt; push Not at hlt
          rcases not_and_or.mp h1 with h1a | h1b
          · push Not at h1a
            rcases not_and_or.mp h2 with h2a | h2b
            · push Not at h2a; linarith
            · push Not at h2b; linarith
          · push Not at h1b
            rcases not_and_or.mp h2 with h2a | h2b
            · push Not at h2a; linarith
            · push Not at h2b; linarith
        have h3b : dist C B ≤ dist A B := by
          rw [dist_comm C B]
          rw [dist_comm A C] at h1; rw [dist_comm B A] at h2
          by_contra hlt; push Not at hlt
          rcases not_and_or.mp h1 with h1a | h1b
          · push Not at h1a; linarith
          · push Not at h1b
            rcases not_and_or.mp h2 with h2a | h2b
            · push Not at h2a; linarith
            · push Not at h2b; linarith
        exact hlongest hnc.rotate.rotate h3a h3b
  intro X Y Z hnc' hXY hXZ
  have hbh := triangle_area_ge_base_mul_height hnc' hXY hXZ
  have hh_le_h : triangleHeight X Y Z ≤ Metric.infDist X (geodesicSegment Y Z) :=
    triangleHeight_le_infDist_bc X Y Z
  have hh_le_yz : triangleHeight X Y Z ≤ dist Y Z := by
    calc triangleHeight X Y Z ≤ Metric.infDist Y (geodesicSegment Z X) :=
          triangleHeight_le_infDist_ca X Y Z
      _ ≤ dist Y Z := Metric.infDist_le_dist_of_mem (left_mem_geodesicSegment Z X)
  have hsq' : min 1 (triangleHeight X Y Z ^ 2) =
      min 1 (triangleHeight X Y Z) * min 1 (triangleHeight X Y Z) := by
    have hh : 0 ≤ triangleHeight X Y Z := triangleHeight_nonneg X Y Z
    by_cases h1 : triangleHeight X Y Z ≤ 1
    · rw [min_eq_right (by nlinarith : triangleHeight X Y Z ^ 2 ≤ 1), min_eq_right h1, sq]
    · push Not at h1
      rw [min_eq_left (by nlinarith : 1 ≤ triangleHeight X Y Z ^ 2), min_eq_left h1.le, mul_one]
  rw [hsq']
  have h0 : 0 ≤ min 1 (triangleHeight X Y Z) := le_min zero_le_one (triangleHeight_nonneg X Y Z)
  have h1 : min 1 (triangleHeight X Y Z) ≤ min 1 (dist Y Z) := min_le_min_left 1 hh_le_yz
  have h2 : min 1 (triangleHeight X Y Z) ≤ min 1 (Metric.infDist X (geodesicSegment Y Z)) :=
    min_le_min_left 1 hh_le_h
  have hprod : min 1 (triangleHeight X Y Z) * min 1 (triangleHeight X Y Z) ≤
      min 1 (dist Y Z) * min 1 (Metric.infDist X (geodesicSegment Y Z)) :=
    mul_le_mul h1 h2 h0 (h0.trans h1)
  linarith

end Papers.arxiv_2108_07441

