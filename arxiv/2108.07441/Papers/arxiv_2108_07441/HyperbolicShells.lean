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

public import Papers.arxiv_2108_07441.HyperbolicIncircle

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Complex.UpperHalfPlane.HalfPlane
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle.Convex

/-!
# Far-Vertex Angles and Hyperbolic Triangle Shells (Lemma 7 and Shell Packing)

This module builds on `HyperbolicIncircle` to prove Lemma 7 (`lem:far-angle`) and the hyperbolic
triangle decomposition, exponential two-side proximity bound, and unit-shell packing bounds used
in Theorems 3, 4, and 5 of David Eppstein's *"Limitations on Realistic Hyperbolic Graph Drawing"*
(`arXiv:2108.07441`):

* **Lemma 7 (`lem:far-angle`, `main.tex:180-183`)**: `lemma_far_angle`.
* **Six-right-triangle decomposition**: `triangle_subset_six_right_triangles`.
* **Exponential two-side proximity bound** (for Theorem 5):
  `exists_two_sides_exp_close_of_mem_triangle`.
* **Hyperbolic triangle shell packing** (for Theorems 3, 4, and 5): `card_triangle_shell_le`.
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup MeasureTheory Metric Set UpperHalfPlane
open TauCeti.UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace Papers.arxiv_2108_07441

/-! ### 3. Lemma 7 (`lem:far-angle`) -/

/-- **Lemma 7 (`lem:far-angle`, `main.tex:180-183`)**: Let `A` be a vertex of a non-collinear
hyperbolic triangle `A B C` with inscribed circle centered at `I` of radius `r`. Then the angle
at `A` is exponentially small in `dist A I`:
`interiorAngle A B C ≤ 9 * Real.exp (-dist A I)`. -/
theorem lemma_far_angle {A B C I : ℍ} {r : ℝ} (hnc : NonCollinearH A B C)
    (hinc : IsIncircle A B C I r) :
    interiorAngle A B C ≤ 9 * Real.exp (-dist A I) := by
  by_cases hd1 : dist A I ≤ 1
  · -- For `dist A I ≤ 1`, `9 * exp (-dist A I) ≥ 9 * exp (-1) > 3.3 > π ≥ interiorAngle A B C`!
    have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpi : π < 3.15 := Real.pi_lt_d2
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-dist A I) := Real.exp_le_exp.mpr (by linarith)
    have h9 : π ≤ 9 * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
      nlinarith [Real.pi_pos, Real.exp_pos 1]
    exact (interiorAngle_le_pi A B C).trans (h9.trans (by linarith))
  push Not at hd1
  obtain ⟨Fc, _, Fb, hFc, _, hFb, hdFc, _, hdFb,
    hrtAFc, _, _, _, _, hrtAFb⟩ := incircle_feet hnc hinc
  have hr_lt : r < Real.log (Real.sqrt 3) := inradius_lt_log_sqrt_three hnc hinc
  have hsh_r_lt : Real.sinh r < 1 / Real.sqrt 3 := by
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
    have hlog : Real.sinh (Real.log (Real.sqrt 3)) = 1 / Real.sqrt 3 := by
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_log h3]
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [h3.ne']; linarith
    rw [← hlog]
    exact Real.sinh_strictMono hr_lt
  -- `interiorAngle A B C = interiorAngle A Fc Fb ≤ interiorAngle A Fc I + interiorAngle A I Fb`!
  have hgb_AB : geodesicBetween A Fc = geodesicBetween A B := by
    obtain ⟨t, ⟨ht0, htd⟩, hFc_eq⟩ := (mem_geodesicSegment_iff A B Fc).mp
      (mem_openGeodesicSegment_iff.mp hFc).1
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦
      (mem_openGeodesicSegment_iff.mp hFc).2.1
        (hFc_eq.symm.trans (by rw [← h0, geodesicLine_geodesicBetween_zero]))
    have h1 := geodesicBetween_geodesicLine_of_lt (geodesicBetween A B) ht_pos
    rw [geodesicLine_geodesicBetween_zero, hFc_eq, Matrix.SpecialLinearGroup.dilation_zero,
      QuotientGroup.mk_one, mul_one] at h1
    exact h1
  have hgb_AC : geodesicBetween A Fb = geodesicBetween A C := by
    obtain ⟨t, ⟨ht0, htd⟩, hFb_eq⟩ := (mem_geodesicSegment_iff A C Fb).mp
      (geodesicSegment_comm C A ▸ (mem_openGeodesicSegment_iff.mp hFb).1)
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦
      (mem_openGeodesicSegment_iff.mp hFb).2.2
        (hFb_eq.symm.trans (by rw [← h0, geodesicLine_geodesicBetween_zero]))
    have h1 := geodesicBetween_geodesicLine_of_lt (geodesicBetween A C) ht_pos
    rw [geodesicLine_geodesicBetween_zero, hFb_eq, Matrix.SpecialLinearGroup.dilation_zero,
      QuotientGroup.mk_one, mul_one] at h1
    exact h1
  have htri : interiorAngle A B C ≤ interiorAngle A I Fc + interiorAngle A I Fb := by
    have h1 : interiorAngle A B C = interiorAngle A Fc Fb := by
      simp only [interiorAngle_def, hgb_AB, hgb_AC]
    rw [h1, interiorAngle_comm A Fc I]
    simp only [interiorAngle_def, geodesicAngle_def]
    exact InnerProductGeometry.angle_le_angle_add_angle _ _ _
  -- Bound each acute angle `θ ∈ {interiorAngle A I Fc, interiorAngle A I Fb}` via Jordan's
  -- inequality `θ ≤ (π / 2) * sin θ` and `sin θ = sinh r / sinh (dist A I)`!
  have hangle_bound : ∀ {F : ℍ}, IsRightTriangleH I A F → dist I F = r →
      interiorAngle A I F ≤ (π / 2) * (Real.sinh r / Real.sinh (dist A I)) := by
    intro F hrt hdF
    have hsin := sin_angle_right_triangle hrt
    rw [dist_comm F I, hdF, dist_comm I A] at hsin
    have hlt : interiorAngle A I F < π / 2 := hrt.angle_lt_pi_div_two
    have hnn : 0 ≤ interiorAngle A I F := interiorAngle_nonneg _ _ _
    have hjordan : (2 / π) * interiorAngle A I F ≤ Real.sin (interiorAngle A I F) :=
      Real.mul_le_sin hnn hlt.le
    rw [hsin] at hjordan
    have hpi_pos : 0 < π := Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left hjordan (by positivity : 0 ≤ π / 2)
    have hcancel : (π / 2) * ((2 / π) * interiorAngle A I F) = interiorAngle A I F := by
      field_simp [hpi_pos.ne']
    linarith
  have h1 := hangle_bound hrtAFc hdFc
  have h2 := hangle_bound hrtAFb hdFb
  -- For `d = dist A I > 1`: `sinh d ≥ 0.43 * exp d`!
  have hsh_d_ge : 0.43 * Real.exp (dist A I) ≤ Real.sinh (dist A I) := by
    rw [Real.sinh_eq]
    have he1 : 2.71 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : 7.3 < Real.exp (2 * dist A I) := by
      have h1' : Real.exp (2 * (1 : ℝ)) ≤ Real.exp (2 * dist A I) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2' : Real.exp (2 * (1 : ℝ)) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right he2.le (Real.exp_pos (-dist A I)).le
    have hsimp : Real.exp (2 * dist A I) * Real.exp (-dist A I) = Real.exp (dist A I) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsimp] at hmul
    linarith [Real.exp_pos (-dist A I)]
  have hsh_d_pos : 0 < Real.sinh (dist A I) := Real.sinh_pos_iff.mpr (by linarith)
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hsqrt3 : 1.7 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hfrac : π * (Real.sinh r / Real.sinh (dist A I)) ≤ 9 * Real.exp (-dist A I) := by
    have hsh_r_le : Real.sinh r ≤ 1 / 1.7 := by
      have : 1 / Real.sqrt 3 ≤ 1 / 1.7 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hsqrt3.le
      linarith
    have hdiv : Real.sinh r / Real.sinh (dist A I) ≤ (1 / 1.7) / (0.43 * Real.exp (dist A I)) :=
      div_le_div₀ (by positivity) hsh_r_le (by positivity) hsh_d_ge
    have h1' : π * (Real.sinh r / Real.sinh (dist A I)) ≤
        3.15 * ((1 / 1.7) / (0.43 * Real.exp (dist A I))) := by
      exact mul_le_mul hpi.le hdiv (div_nonneg (Real.sinh_nonneg_iff.mpr hinc.radius_pos.le)
        hsh_d_pos.le) (by norm_num)
    have h2' : 3.15 * ((1 / 1.7) / (0.43 * Real.exp (dist A I))) ≤ 9 * Real.exp (-dist A I) := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      have hexp_pos : 0 < Real.exp (dist A I) := Real.exp_pos _
      field_simp [hexp_pos.ne']
      norm_num
    exact h1'.trans h2'
  linarith

/-! ### 4. Six-Subtriangle Decomposition, Exponential Crossing Bound, and Shell Packing -/

/-- The six right triangles formed by the incenter `I`, vertices `A, B, C`, and feet `Fc, Fa, Fb`
cover `triangle A B C`. -/
theorem triangle_subset_six_right_triangles {A B C I Fc Fa Fb : ℍ}
    (hnc : NonCollinearH A B C)
    (hI : I ∈ triangle A B C)
    (hFc : Fc ∈ geodesicSegment A B)
    (hFa : Fa ∈ geodesicSegment B C)
    (hFb : Fb ∈ geodesicSegment C A)
    (hncAFc : NonCollinearH I A Fc) (hncBFc : NonCollinearH I B Fc)
    (hncBFa : NonCollinearH I B Fa) (hncCFa : NonCollinearH I C Fa)
    (hncCFb : NonCollinearH I C Fb) (hncAFb : NonCollinearH I A Fb) :
    triangle A B C ⊆
      triangle I A Fc ∪ triangle I B Fc ∪ triangle I B Fa ∪
      triangle I C Fa ∪ triangle I C Fb ∪ triangle I A Fb := by
  -- First show `triangle A B C ⊆ triangle I A B ∪ triangle I B C ∪ triangle I C A` in `parabolaMap`
  -- coordinates, then split each `triangle I X Y` at `F ∈ geodesicSegment X Y`!
  have hsplit_edge : ∀ {X Y F p : ℍ}, NonCollinearH I X Y →
      F ∈ geodesicSegment X Y → NonCollinearH I X F → NonCollinearH I Y F →
      p ∈ triangle I X Y → p ∈ triangle I X F ∨ p ∈ triangle I Y F := by
    intro X Y F p hncXY hF hncXF hncYF hp
    have hp_eucl : parabolaMap p ∈
        convexHull ℝ ({parabolaMap I, parabolaMap X, parabolaMap Y} : Set ℂ) := by
      rw [← parabolaMap_image_triangle hncXY]; exact ⟨p, hp, rfl⟩
    have hF_eucl : parabolaMap F ∈ segment ℝ (parabolaMap X) (parabolaMap Y) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨F, hF, rfl⟩
    rcases hF_eucl with ⟨a, b, ha, hb, hab, hF_eq⟩
    have hmem_tri : ∀ {U V : ℍ}, NonCollinearH I U V →
        ∀ cI cU cV : ℝ, 0 ≤ cI → 0 ≤ cU → 0 ≤ cV → cI + cU + cV = 1 →
        cI • parabolaMap I + cU • parabolaMap U + cV • parabolaMap V = parabolaMap p →
        p ∈ triangle I U V := by
      intro U V hncUV cI cU cV hcI hcU hcV hcsum hceq
      have hmem : parabolaMap p ∈ parabolaMap '' triangle I U V := by
        rw [parabolaMap_image_triangle hncUV, mem_convexHull_triple_iff]
        exact ⟨cI, cU, cV, hcI, hcU, hcV, hcsum, hceq⟩
      rcases hmem with ⟨p', hp', heq⟩
      rwa [← parabolaMap_injective heq]
    obtain ⟨wI, wX, wY, hwI, hwX, hwY, hwsum0, hp_eq0⟩ :=
      (mem_convexHull_triple_iff (parabolaMap I) (parabolaMap X) (parabolaMap Y) _).mp hp_eucl
    obtain ⟨wXY, u, v, hwXY, hwsum, hu, hv, huv, hp_eq⟩ :
        ∃ wXY u v : ℝ, 0 ≤ wXY ∧ wI + wXY = 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧
          wI • parabolaMap I + wXY • (u • parabolaMap X + v • parabolaMap Y) = parabolaMap p := by
      by_cases hXY0 : wX + wY = 0
      · have hwX0 : wX = 0 := by linarith
        have hwY0 : wY = 0 := by linarith
        refine ⟨0, 1, 0, le_rfl, by linarith, zero_le_one, le_rfl, by norm_num, ?_⟩
        rw [hwX0, hwY0, zero_smul, zero_smul, add_zero, add_zero] at hp_eq0
        simpa using hp_eq0
      · have hXY_pos : 0 < wX + wY := lt_of_le_of_ne (by linarith) (Ne.symm hXY0)
        refine ⟨wX + wY, wX / (wX + wY), wY / (wX + wY), hXY_pos.le, by linarith,
          div_nonneg hwX hXY_pos.le, div_nonneg hwY hXY_pos.le,
          by rw [← add_div, div_self hXY_pos.ne'], ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hXY_pos.ne',
          mul_div_cancel₀ _ hXY_pos.ne']
        convert hp_eq0 using 1; module
    by_cases hua : a ≤ u
    · -- `q ∈ segment pX pF`! Since `b = 1 - a`, `v = 1 - u ≤ b`!
      left
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        have hu1 : u = 1 := by linarith
        have hv0 : v = 0 := by linarith
        refine hmem_tri hncXF wI wXY 0 hwI hwXY le_rfl (by linarith) ?_
        rw [← hp_eq, hu1, hv0]; module
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        refine hmem_tri hncXF wI (wXY * (u - a * v / b)) (wXY * (v / b))
          hwI (mul_nonneg hwXY (by rw [sub_nonneg, div_le_iff₀ hb_pos]; nlinarith))
          (mul_nonneg hwXY (div_nonneg hv hb_pos.le))
          (by field_simp [hb_pos.ne']; linear_combination b * hwsum + wXY * b * huv - wXY * v * hab)
          ?_
        rw [← hp_eq, ← hF_eq]
        have h1 : wXY * (u - a * v / b) + wXY * (v / b) * a = wXY * u := by
          field_simp [hb_pos.ne']; ring
        have h2 : wXY * (v / b) * b = wXY * v := by field_simp [hb_pos.ne']
        calc wI • parabolaMap I + (wXY * (u - a * v / b)) • parabolaMap X +
              (wXY * (v / b)) • (a • parabolaMap X + b • parabolaMap Y)
            = wI • parabolaMap I + (wXY * (u - a * v / b) + wXY * (v / b) * a) • parabolaMap X +
              (wXY * (v / b) * b) • parabolaMap Y := by module
          _ = wI • parabolaMap I + (wXY * u) • parabolaMap X + (wXY * v) • parabolaMap Y := by
              rw [h1, h2]
          _ = wI • parabolaMap I + wXY • (u • parabolaMap X + v • parabolaMap Y) := by module
    · -- `u < a`, so `q ∈ segment pF pY`!
      right
      push Not at hua
      have ha_pos : 0 < a := lt_of_le_of_lt hu hua
      refine hmem_tri hncYF wI (wXY * (v - b * u / a)) (wXY * (u / a))
        hwI (mul_nonneg hwXY (by rw [sub_nonneg, div_le_iff₀ ha_pos]; nlinarith))
        (mul_nonneg hwXY (div_nonneg hu ha_pos.le))
        (by field_simp [ha_pos.ne']; linear_combination a * hwsum + wXY * a * huv - wXY * u * hab)
        ?_
      rw [← hp_eq, ← hF_eq]
      have h1 : wXY * (v - b * u / a) + wXY * (u / a) * b = wXY * v := by
        field_simp [ha_pos.ne']; ring
      have h2 : wXY * (u / a) * a = wXY * u := by field_simp [ha_pos.ne']
      calc wI • parabolaMap I + (wXY * (v - b * u / a)) • parabolaMap Y +
            (wXY * (u / a)) • (a • parabolaMap X + b • parabolaMap Y)
          = wI • parabolaMap I + (wXY * (u / a) * a) • parabolaMap X +
            (wXY * (v - b * u / a) + wXY * (u / a) * b) • parabolaMap Y := by module
        _ = wI • parabolaMap I + (wXY * u) • parabolaMap X + (wXY * v) • parabolaMap Y := by
            rw [h1, h2]
        _ = wI • parabolaMap I + wXY • (u • parabolaMap X + v • parabolaMap Y) := by module
  -- Now prove `p ∈ triangle A B C → p ∈ triangle I A B ∨ p ∈ triangle I B C ∨ p ∈ triangle I C A`!
  intro p hp
  have htri3 : ∀ {wA wB wC : ℝ}, 0 ≤ wA → 0 ≤ wB → 0 ≤ wC → wA + wB + wC = 1 →
      parabolaMap I = wA • parabolaMap A + wB • parabolaMap B + wC • parabolaMap C →
      ∀ {uA uB uC : ℝ}, 0 ≤ uA → 0 ≤ uB → 0 ≤ uC → uA + uB + uC = 1 →
      parabolaMap p = uA • parabolaMap A + uB • parabolaMap B + uC • parabolaMap C →
      p ∈ triangle I A Fc ∪ triangle I B Fc ∪ triangle I B Fa ∪
        triangle I C Fa ∪ triangle I C Fb ∪ triangle I A Fb := by
    intro wA wB wC hwA hwB hwC hwsum hI_eq uA uB uC huA huB huC husum hp_eq
    -- Wait: since `hncAFc`, `hncBFc`, ..., `I` does not lie on `AB`, `BC`, or `CA`, so
    -- `wA, wB, wC > 0`! Compare the 3 ratios `uA / wA`, `uB / wB`, `uC / wC`: the smallest one
    -- `λ = min (uA/wA, uB/wB, uC/wC) ∈ [0, 1]` writes `p` as a convex combination of `I` and the
    -- opposite two vertices!
    have hwA_pos : 0 < wA := lt_of_le_of_ne hwA fun h0 ↦ by
      have hseg : parabolaMap I ∈ segment ℝ (parabolaMap B) (parabolaMap C) :=
        ⟨wB, wC, hwB, hwC, by linarith, by
          rw [← h0, zero_smul, zero_add] at hI_eq; exact hI_eq.symm⟩
      rw [← parabolaMap_image_geodesicSegment] at hseg
      rcases hseg with ⟨u, hu, heq⟩
      have hI_on : I ∈ Set.range (geodesicLine (geodesicBetween B C)) :=
        (parabolaMap_injective heq) ▸ geodesicSegment_subset_range_geodesicLine B C hu
      have hFa_on : Fa ∈ Set.range (geodesicLine (geodesicBetween B C)) :=
        geodesicSegment_subset_range_geodesicLine B C hFa
      have heq_l := range_geodesicLine_eq_of_mem hncBFa.ne_bc
        (mem_range_geodesicLine_geodesicBetween_left B Fa)
        (mem_range_geodesicLine_geodesicBetween_right B Fa)
        (mem_range_geodesicLine_geodesicBetween_left B C) hFa_on
      exact hncBFa.rotate.notMem_range (heq_l ▸ hI_on)
    have hwB_pos : 0 < wB := lt_of_le_of_ne hwB fun h0 ↦ by
      have hseg : parabolaMap I ∈ segment ℝ (parabolaMap C) (parabolaMap A) :=
        ⟨wC, wA, hwC, hwA, by linarith, by
          rw [← h0, zero_smul, add_zero] at hI_eq; rw [add_comm]; exact hI_eq.symm⟩
      rw [← parabolaMap_image_geodesicSegment] at hseg
      rcases hseg with ⟨u, hu, heq⟩
      have hI_on : I ∈ Set.range (geodesicLine (geodesicBetween C A)) :=
        (parabolaMap_injective heq) ▸ geodesicSegment_subset_range_geodesicLine C A hu
      have hFb_on : Fb ∈ Set.range (geodesicLine (geodesicBetween C A)) :=
        geodesicSegment_subset_range_geodesicLine C A hFb
      have heq_l := range_geodesicLine_eq_of_mem hncCFb.ne_bc
        (mem_range_geodesicLine_geodesicBetween_left C Fb)
        (mem_range_geodesicLine_geodesicBetween_right C Fb)
        (mem_range_geodesicLine_geodesicBetween_left C A) hFb_on
      exact hncCFb.rotate.notMem_range (heq_l ▸ hI_on)
    have hwC_pos : 0 < wC := lt_of_le_of_ne hwC fun h0 ↦ by
      have hseg : parabolaMap I ∈ segment ℝ (parabolaMap A) (parabolaMap B) :=
        ⟨wA, wB, hwA, hwB, by linarith, by
          rw [← h0, zero_smul, add_zero] at hI_eq; exact hI_eq.symm⟩
      rw [← parabolaMap_image_geodesicSegment] at hseg
      rcases hseg with ⟨u, hu, heq⟩
      have hI_on : I ∈ Set.range (geodesicLine (geodesicBetween A B)) :=
        (parabolaMap_injective heq) ▸ geodesicSegment_subset_range_geodesicLine A B hu
      have hFc_on : Fc ∈ Set.range (geodesicLine (geodesicBetween A B)) :=
        geodesicSegment_subset_range_geodesicLine A B hFc
      have heq_l := range_geodesicLine_eq_of_mem hncAFc.ne_bc
        (mem_range_geodesicLine_geodesicBetween_left A Fc)
        (mem_range_geodesicLine_geodesicBetween_right A Fc)
        (mem_range_geodesicLine_geodesicBetween_left A B) hFc_on
      exact hncAFc.rotate.notMem_range (heq_l ▸ hI_on)
    have hncIAB : NonCollinearH I A B := by
      have h1 : NonCollinearH A B I := nonCollinearH_mk hnc.ne_ab fun hmem ↦ by
        have hFc_on : Fc ∈ Set.range (geodesicLine (geodesicBetween A B)) :=
          geodesicSegment_subset_range_geodesicLine A B hFc
        have heq_l := range_geodesicLine_eq_of_mem hncAFc.ne_bc
          (mem_range_geodesicLine_geodesicBetween_left A Fc)
          (mem_range_geodesicLine_geodesicBetween_right A Fc)
          (mem_range_geodesicLine_geodesicBetween_left A B) hFc_on
        exact hncAFc.rotate.notMem_range (heq_l ▸ hmem)
      exact h1.rotate.rotate
    have hncIBC : NonCollinearH I B C := by
      have h1 : NonCollinearH B C I := nonCollinearH_mk hnc.ne_bc fun hmem ↦ by
        have hFa_on : Fa ∈ Set.range (geodesicLine (geodesicBetween B C)) :=
          geodesicSegment_subset_range_geodesicLine B C hFa
        have heq_l := range_geodesicLine_eq_of_mem hncBFa.ne_bc
          (mem_range_geodesicLine_geodesicBetween_left B Fa)
          (mem_range_geodesicLine_geodesicBetween_right B Fa)
          (mem_range_geodesicLine_geodesicBetween_left B C) hFa_on
        exact hncBFa.rotate.notMem_range (heq_l ▸ hmem)
      exact h1.rotate.rotate
    have hncICA : NonCollinearH I C A := by
      have h1 : NonCollinearH C A I := nonCollinearH_mk hnc.ne_ac.symm fun hmem ↦ by
        have hFb_on : Fb ∈ Set.range (geodesicLine (geodesicBetween C A)) :=
          geodesicSegment_subset_range_geodesicLine C A hFb
        have heq_l := range_geodesicLine_eq_of_mem hncCFb.ne_bc
          (mem_range_geodesicLine_geodesicBetween_left C Fb)
          (mem_range_geodesicLine_geodesicBetween_right C Fb)
          (mem_range_geodesicLine_geodesicBetween_left C A) hFb_on
        exact hncCFb.rotate.notMem_range (heq_l ▸ hmem)
      exact h1.rotate.rotate
    have hmem_tri : ∀ {U V : ℍ}, NonCollinearH I U V →
        ∀ cI cU cV : ℝ, 0 ≤ cI → 0 ≤ cU → 0 ≤ cV → cI + cU + cV = 1 →
        cI • parabolaMap I + cU • parabolaMap U + cV • parabolaMap V = parabolaMap p →
        p ∈ triangle I U V := by
      intro U V hncUV cI cU cV hcI hcU hcV hcsum hceq
      have hmem : parabolaMap p ∈ parabolaMap '' triangle I U V := by
        rw [parabolaMap_image_triangle hncUV, mem_convexHull_triple_iff]
        exact ⟨cI, cU, cV, hcI, hcU, hcV, hcsum, hceq⟩
      rcases hmem with ⟨p', hp', heq⟩
      rwa [← parabolaMap_injective heq]
    set rA := uA / wA
    set rB := uB / wB
    set rC := uC / wC
    by_cases hC_min : rC ≤ rA ∧ rC ≤ rB
    · have hp_IAB : p ∈ triangle I A B := by
        refine hmem_tri hncIAB rC (uA - rC * wA) (uB - rC * wB)
          (div_nonneg huC hwC_pos.le)
          (sub_nonneg.mpr ((le_div_iff₀ hwA_pos).mp hC_min.1))
          (sub_nonneg.mpr ((le_div_iff₀ hwB_pos).mp hC_min.2))
          (by have h := div_mul_cancel₀ uC hwC_pos.ne'
              linear_combination husum - rC * hwsum + h) ?_
        rw [hI_eq, hp_eq]
        have : rC * wC = uC := div_mul_cancel₀ uC hwC_pos.ne'
        calc rC • (wA • parabolaMap A + wB • parabolaMap B + wC • parabolaMap C) +
              (uA - rC * wA) • parabolaMap A + (uB - rC * wB) • parabolaMap B
            = uA • parabolaMap A + uB • parabolaMap B + (rC * wC) • parabolaMap C := by module
          _ = uA • parabolaMap A + uB • parabolaMap B + uC • parabolaMap C := by rw [this]
      rcases hsplit_edge hncIAB hFc hncAFc hncBFc hp_IAB with h1 | h2
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
    · by_cases hA_min : rA ≤ rB ∧ rA ≤ rC
      · have hp_IBC : p ∈ triangle I B C := by
          refine hmem_tri hncIBC rA (uB - rA * wB) (uC - rA * wC)
            (div_nonneg huA hwA_pos.le)
            (sub_nonneg.mpr ((le_div_iff₀ hwB_pos).mp hA_min.1))
            (sub_nonneg.mpr ((le_div_iff₀ hwC_pos).mp hA_min.2))
            (by have h := div_mul_cancel₀ uA hwA_pos.ne'
                linear_combination husum - rA * hwsum + h) ?_
          rw [hI_eq, hp_eq]
          have : rA * wA = uA := div_mul_cancel₀ uA hwA_pos.ne'
          calc rA • (wA • parabolaMap A + wB • parabolaMap B + wC • parabolaMap C) +
                (uB - rA * wB) • parabolaMap B + (uC - rA * wC) • parabolaMap C
              = (rA * wA) • parabolaMap A + uB • parabolaMap B + uC • parabolaMap C := by module
            _ = uA • parabolaMap A + uB • parabolaMap B + uC • parabolaMap C := by rw [this]
        rcases hsplit_edge hncIBC hFa hncBFa hncCFa hp_IBC with h1 | h2
        · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
        · exact Or.inl (Or.inl (Or.inr h2))
      · have hB_min : rB ≤ rC ∧ rB ≤ rA := by
          rcases not_and_or.mp hC_min with h1 | h1 <;> rcases not_and_or.mp hA_min with h2 | h2 <;>
            constructor <;> linarith
        have hp_ICA : p ∈ triangle I C A := by
          refine hmem_tri hncICA rB (uC - rB * wC) (uA - rB * wA)
            (div_nonneg huB hwB_pos.le)
            (sub_nonneg.mpr ((le_div_iff₀ hwC_pos).mp hB_min.1))
            (sub_nonneg.mpr ((le_div_iff₀ hwA_pos).mp hB_min.2))
            (by have h := div_mul_cancel₀ uB hwB_pos.ne'
                linear_combination husum - rB * hwsum + h) ?_
          rw [hI_eq, hp_eq]
          have : rB * wB = uB := div_mul_cancel₀ uB hwB_pos.ne'
          calc rB • (wA • parabolaMap A + wB • parabolaMap B + wC • parabolaMap C) +
                (uC - rB * wC) • parabolaMap C + (uA - rB * wA) • parabolaMap A
              = uA • parabolaMap A + (rB * wB) • parabolaMap B + uC • parabolaMap C := by module
            _ = uA • parabolaMap A + uB • parabolaMap B + uC • parabolaMap C := by rw [this]
        rcases hsplit_edge hncICA hFb hncCFb hncAFb hp_ICA with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
  have hbary : ∀ x ∈ triangle A B C, ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
      parabolaMap x = a • parabolaMap A + b • parabolaMap B + c • parabolaMap C := by
    intro x hx
    have hx' : parabolaMap x ∈
        convexHull ℝ ({parabolaMap A, parabolaMap B, parabolaMap C} : Set ℂ) := by
      rw [← parabolaMap_image_triangle hnc]; exact ⟨x, hx, rfl⟩
    obtain ⟨a, b, c, ha, hb, hc, hsum, heq⟩ := (mem_convexHull_triple_iff _ _ _ _).mp hx'
    exact ⟨a, b, c, ha, hb, hc, hsum, heq.symm⟩
  obtain ⟨wA, wB, wC, hwA, hwB, hwC, hwsum, hI_eq⟩ := hbary I hI
  obtain ⟨uA, uB, uC, huA, huB, huC, husum, hp_eq⟩ := hbary p hp
  exact htri3 hwA hwB hwC hwsum hI_eq huA huB huC husum hp_eq

/-- Helper 1 for `right_triangle_sides_exp_close`: the perpendicular foot parameter `tH` of `x`
onto the side line `V W` (`W ∈ {F, I}`) of right triangle `△ I V F` satisfies `0 ≤ tH`. -/
private theorem right_triangle_foot_nonneg {I V F W x u : ℍ} {tH : ℝ}
    (hrt : IsRightTriangleH I V F) (hx : x ∈ triangle I V F)
    (hu_IF : u ∈ geodesicSegment I F) (hx_Vu : x ∈ geodesicSegment V u)
    (hW : W = F ∨ W = I)
    (hinf_H : Metric.infDist x (Set.range (geodesicLine (geodesicBetween V W))) =
      dist x (geodesicLine (geodesicBetween V W) tH))
    (hperp_H : x ∉ Set.range (geodesicLine (geodesicBetween V W)) → ∀ t, t ≠ tH →
      interiorAngle (geodesicLine (geodesicBetween V W) tH) x
        (geodesicLine (geodesicBetween V W) t) = π / 2) :
    0 ≤ tH := by
  set g := geodesicBetween V W
  have hVW : V ≠ W := by
    rcases hW with rfl | rfl
    · exact hrt.nonCollinear.ne_bc
    · exact hrt.nonCollinear.ne_ab.symm
  by_contra hneg; push Not at hneg
  have hH_ne_V : geodesicLine g tH ≠ V := fun heq ↦
    hneg.ne (geodesicLine_injective g
      (heq.trans (geodesicLine_geodesicBetween_zero V W).symm))
  by_cases hx_on : x ∈ Set.range (geodesicLine g)
  · have hx_seg : x ∈ geodesicSegment V W := by
      rcases hW with hWF | hWI
      · rw [hWF, ← triangle_inter_range_geodesicLine hrt.nonCollinear.ne_bc
          hrt.nonCollinear.rotate.notMem_range, triangle_rotate I V F]
        exact ⟨hx, by simpa [g, hWF] using hx_on⟩
      · rw [hWI, ← triangle_inter_range_geodesicLine hrt.nonCollinear.ne_ab.symm
          hrt.nonCollinear.swap_left.notMem_range, triangle_swap_left]
        exact ⟨hx, by simpa [g, hWI] using hx_on⟩
    have hx_eq : x = geodesicLine g tH := by
      have h0 : dist x (geodesicLine g tH) = 0 := by
        rw [← hinf_H, Metric.infDist_zero_of_mem hx_on]
      exact dist_eq_zero.mp h0
    rw [hx_eq, mem_geodesicSegment_iff] at hx_seg
    rcases hx_seg with ⟨s, ⟨hs0, _⟩, hs_eq⟩
    have : s = tH := geodesicLine_injective g hs_eq
    linarith
  · have h90 := hperp_H hx_on 0 hneg.ne'
    rw [geodesicLine_geodesicBetween_zero] at h90
    have hnc_xVH : NonCollinearH x V (geodesicLine g tH) := by
      have h1 : NonCollinearH V (geodesicLine g tH) x := by
        refine nonCollinearH_mk hH_ne_V.symm fun hmem ↦ hx_on ?_
        have heq := range_geodesicLine_eq_of_mem hH_ne_V.symm
          (mem_range_geodesicLine_geodesicBetween_left _ _)
          (mem_range_geodesicLine_geodesicBetween_right _ _)
          ⟨0, geodesicLine_geodesicBetween_zero V W⟩ ⟨tH, rfl⟩
        rwa [← heq]
      exact h1.rotate.rotate
    have hlt90 : interiorAngle V x (geodesicLine g tH) < π / 2 :=
      (isRightTriangleH_mk hnc_xVH h90).angle_lt_pi_div_two
    have hgb_VH : geodesicBetween V (geodesicLine g tH) = g * TauCeti.pslS := by
      have h1 : V = geodesicLine g 0 := (geodesicLine_geodesicBetween_zero V W).symm
      have hne : geodesicLine g tH ≠ geodesicLine g 0 := by rwa [← h1]
      rw [h1, geodesicBetween_swap hne, geodesicBetween_geodesicLine_of_lt g hneg]
      have hd0 : dist (geodesicLine g tH) (geodesicLine g 0) = -tH := by
        rw [dist_geodesicLine, sub_zero, abs_of_neg hneg]
      rw [hd0, ← Matrix.SpecialLinearGroup.dilation_inv, QuotientGroup.mk_inv,
        mul_assoc g, mul_inv_cancel, mul_one]
    have hsupp : interiorAngle V x (geodesicLine g tH) + interiorAngle V W x = π := by
      rw [interiorAngle_def, interiorAngle_def, hgb_VH,
        geodesicAngle_comm (geodesicBetween V x), geodesicAngle_mul_pslS_left,
        geodesicAngle_comm g]
      ring
    have hVx : V ≠ x :=
      fun heq ↦ hx_on (heq ▸ mem_range_geodesicLine_geodesicBetween_left V W)
    have hgb_Vu : geodesicBetween V x = geodesicBetween V u := by
      rw [mem_geodesicSegment_iff] at hx_Vu
      rcases hx_Vu with ⟨s, ⟨hs0, _⟩, hs_eq⟩
      have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦
        hVx (by rw [← hs_eq, ← h0, geodesicLine_geodesicBetween_zero])
      have h := geodesicBetween_geodesicLine_of_lt (geodesicBetween V u) hs_pos
      rw [geodesicLine_geodesicBetween_zero, hs_eq,
        Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one] at h
      exact h
    have hVu_ang : interiorAngle V W x < π / 2 := by
      have hang_eq : interiorAngle V W x = interiorAngle V W u := by
        simp only [interiorAngle_def, hgb_Vu]
      rw [hang_eq]
      have hu_off : u ∉ Set.range (geodesicLine g) := fun hu_on ↦ by
        have hVx' : x ∈ Set.range (geodesicLine g) := by
          have h1 : x ∈ geodesicSegment V u := hx_Vu
          have hne_Vu : V ≠ u := fun heq ↦
            hVx (by rw [← heq, geodesicSegment_self,
              Set.mem_singleton_iff] at hx_Vu; exact hx_Vu.symm)
          have heq_l := range_geodesicLine_eq_of_mem hne_Vu
            (mem_range_geodesicLine_geodesicBetween_left V u)
            (mem_range_geodesicLine_geodesicBetween_right V u)
            (mem_range_geodesicLine_geodesicBetween_left V W) hu_on
          exact heq_l ▸ geodesicSegment_subset_range_geodesicLine V u h1
        exact hx_on hVx'
      have hnc_VWu : NonCollinearH V W u := nonCollinearH_mk hVW hu_off
      have hlaw := cosh_dist_law_of_cosines hnc_VWu
      have hcos_pos : 0 < Real.cos (interiorAngle V W u) := by
        have hsh_pos : 0 < Real.sinh (dist V W) * Real.sinh (dist V u) :=
          mul_pos (Real.sinh_pos_iff.mpr (dist_pos.mpr hVW))
            (Real.sinh_pos_iff.mpr (dist_pos.mpr hnc_VWu.ne_ac))
        have hch_lt : Real.cosh (dist W u) < Real.cosh (dist V W) * Real.cosh (dist V u) := by
          rcases hW with hWF | hWI
          · rw [hWF]
            have h90_u : interiorAngle F V u = π / 2 := by
              have hFu : F ≠ u := fun h ↦
                hu_off (h ▸ by simpa [g, hWF] using
                  mem_range_geodesicLine_geodesicBetween_right V F)
              have hgb_Fu : geodesicBetween F u = geodesicBetween F I := by
                rw [geodesicSegment_comm] at hu_IF
                rw [mem_geodesicSegment_iff] at hu_IF
                rcases hu_IF with ⟨s, ⟨hs0, _⟩, hs_eq⟩
                have hs_pos : 0 < s := lt_of_le_of_ne hs0 fun h0 ↦
                  hFu (by rw [← hs_eq, ← h0, geodesicLine_geodesicBetween_zero])
                have h := geodesicBetween_geodesicLine_of_lt (geodesicBetween F I) hs_pos
                rw [geodesicLine_geodesicBetween_zero, hs_eq,
                  Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one,
                    mul_one] at h
                exact h
              have : interiorAngle F V u = interiorAngle F V I := by
                simp only [interiorAngle_def, hgb_Fu]
              rw [this, interiorAngle_comm]; exact hrt.right_angle
            have hnc_VFu : NonCollinearH V F u := hWF ▸ hnc_VWu
            have hpyth := cosh_hypotenuse_right_triangle
              (isRightTriangleH_mk hnc_VFu.swap_right h90_u)
            rw [dist_comm F V] at hpyth
            have hgt1 : 1 < Real.cosh (dist V F) ^ 2 := by
              have := Real.one_lt_cosh.mpr (dist_pos.mpr hrt.nonCollinear.ne_bc).ne'
              nlinarith
            nlinarith [Real.cosh_pos (dist F u), Real.cosh_pos (dist V F)]
          · rw [hWI]
            have h1 : Real.cosh (dist I u) ≤ Real.cosh (dist I F) := by
              apply cosh_le_cosh_of_nonneg dist_nonneg
              rw [mem_geodesicSegment_iff] at hu_IF
              rcases hu_IF with ⟨s, ⟨hs0, hsd⟩, rfl⟩
              have h0 : I = geodesicLine (geodesicBetween I F) 0 :=
                (geodesicLine_geodesicBetween_zero I F).symm
              calc dist I (geodesicLine (geodesicBetween I F) s)
                  = dist (geodesicLine (geodesicBetween I F) 0)
                      (geodesicLine (geodesicBetween I F) s) :=
                    congrArg (fun a ↦ dist a _) h0
                _ = s := by rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs0]
                _ ≤ dist I F := hsd
            have h2 : Real.cosh (dist V I) =
                Real.cosh (dist I F) * Real.cosh (dist F V) := by
              rw [dist_comm V I, dist_comm I F]
              exact cosh_hypotenuse_right_triangle hrt
            have h3 : 1 < Real.cosh (dist V u) :=
              Real.one_lt_cosh.mpr (dist_pos.mpr hnc_VWu.ne_ac).ne'
            have h4 : 1 < Real.cosh (dist F V) :=
              Real.one_lt_cosh.mpr (dist_pos.mpr hrt.nonCollinear.ne_bc.symm).ne'
            have h2' : Real.cosh (dist I F) < Real.cosh (dist V I) := by
              nlinarith [Real.cosh_pos (dist I F)]
            nlinarith [Real.cosh_pos (dist I F), Real.cosh_pos (dist V I)]
        nlinarith
      by_contra hge; push Not at hge
      have : Real.cos (interiorAngle V W u) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge
          (by linarith [interiorAngle_le_pi V W u, Real.pi_pos])
      linarith
    linarith

/-- Helper 2 for `right_triangle_sides_exp_close`: the perpendicular foot parameter `tH` of `x`
onto the side line `V W` (`W ∈ {F, I}`) of right triangle `△ I V F` satisfies `tH ≤ dist V W`. -/
private theorem right_triangle_foot_le_dist {I V F W x u : ℍ} {tH : ℝ}
    (hrt : IsRightTriangleH I V F) (hx : x ∈ triangle I V F)
    (hu_IF : u ∈ geodesicSegment I F) (hx_Vu : x ∈ geodesicSegment V u)
    (hW : W = F ∨ W = I)
    (hinf_H : Metric.infDist x (Set.range (geodesicLine (geodesicBetween V W))) =
      dist x (geodesicLine (geodesicBetween V W) tH))
    (hperp_H : x ∉ Set.range (geodesicLine (geodesicBetween V W)) → ∀ t, t ≠ tH →
      interiorAngle (geodesicLine (geodesicBetween V W) tH) x
        (geodesicLine (geodesicBetween V W) t) = π / 2) :
    tH ≤ dist V W := by
  set g := geodesicBetween V W
  have hVW : V ≠ W := by
    rcases hW with rfl | rfl
    · exact hrt.nonCollinear.ne_bc
    · exact hrt.nonCollinear.ne_ab.symm
  by_contra hgt; push Not at hgt
  have hH_ne_W : geodesicLine g tH ≠ W := fun heq ↦
    hgt.ne' (geodesicLine_injective g
      (heq.trans (geodesicLine_geodesicBetween_dist V W).symm))
  by_cases hx_on : x ∈ Set.range (geodesicLine g)
  · have hx_seg : x ∈ geodesicSegment V W := by
      rcases hW with hWF | hWI
      · rw [hWF, ← triangle_inter_range_geodesicLine hrt.nonCollinear.ne_bc
          hrt.nonCollinear.rotate.notMem_range, triangle_rotate I V F]
        exact ⟨hx, by simpa [g, hWF] using hx_on⟩
      · rw [hWI, ← triangle_inter_range_geodesicLine hrt.nonCollinear.ne_ab.symm
          hrt.nonCollinear.swap_left.notMem_range, triangle_swap_left]
        exact ⟨hx, by simpa [g, hWI] using hx_on⟩
    have hx_eq : x = geodesicLine g tH :=
      dist_eq_zero.mp (by rw [← hinf_H, Metric.infDist_zero_of_mem hx_on])
    rw [hx_eq, mem_geodesicSegment_iff] at hx_seg
    rcases hx_seg with ⟨s, ⟨_, hsd⟩, hs_eq⟩
    have : s = tH := geodesicLine_injective g hs_eq
    linarith
  · have h90 := hperp_H hx_on (dist V W) hgt.ne
    rw [geodesicLine_geodesicBetween_dist] at h90
    have hnc_xWH : NonCollinearH x W (geodesicLine g tH) := by
      have h1 : NonCollinearH W (geodesicLine g tH) x := by
        refine nonCollinearH_mk hH_ne_W.symm fun hmem ↦ hx_on ?_
        have heq := range_geodesicLine_eq_of_mem hH_ne_W.symm
          (mem_range_geodesicLine_geodesicBetween_left _ _)
          (mem_range_geodesicLine_geodesicBetween_right _ _)
          ⟨dist V W, geodesicLine_geodesicBetween_dist V W⟩ ⟨tH, rfl⟩
        rwa [← heq]
      exact h1.rotate.rotate
    have hlt90 : interiorAngle W x (geodesicLine g tH) < π / 2 :=
      (isRightTriangleH_mk hnc_xWH h90).angle_lt_pi_div_two
    have hgb_WV : geodesicBetween W V =
        g * ↑(Matrix.SpecialLinearGroup.dilation (dist V W)) * TauCeti.pslS :=
      geodesicBetween_swap hVW
    have hgb_WH : geodesicBetween W (geodesicLine g tH) =
        g * ↑(Matrix.SpecialLinearGroup.dilation (dist V W)) := by
      have h := geodesicBetween_geodesicLine_of_lt g hgt
      rwa [geodesicLine_geodesicBetween_dist] at h
    have hsupp : interiorAngle W x (geodesicLine g tH) + interiorAngle W V x = π := by
      rw [interiorAngle_def, interiorAngle_def, hgb_WV, hgb_WH,
        geodesicAngle_comm (geodesicBetween W x), geodesicAngle_mul_pslS_left,
        geodesicAngle_comm]
      ring
    have hW_ang_le : interiorAngle W V x ≤ π / 2 := by
      have hnc_WVx : NonCollinearH W V x :=
        nonCollinearH_mk hVW.symm (by
          rw [range_geodesicLine_geodesicBetween_swap]; exact hx_on)
      have hlaw := cosh_dist_law_of_cosines hnc_WVx
      have hcos_nonneg : 0 ≤ Real.cos (interiorAngle W V x) := by
        have hsh_pos : 0 < Real.sinh (dist W V) * Real.sinh (dist W x) :=
          mul_pos (Real.sinh_pos_iff.mpr (dist_pos.mpr hVW.symm))
            (Real.sinh_pos_iff.mpr (dist_pos.mpr hnc_WVx.ne_ac))
        have hx_le_u : dist V x ≤ dist V u := by
          rw [mem_geodesicSegment_iff] at hx_Vu
          rcases hx_Vu with ⟨s, ⟨hs0, hsd⟩, rfl⟩
          have h0 : V = geodesicLine (geodesicBetween V u) 0 :=
            (geodesicLine_geodesicBetween_zero V u).symm
          calc dist V (geodesicLine (geodesicBetween V u) s)
              = dist (geodesicLine (geodesicBetween V u) 0)
                  (geodesicLine (geodesicBetween V u) s) :=
                congrArg (fun a ↦ dist a _) h0
            _ = s := by rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs0]
            _ ≤ dist V u := hsd
        rcases hW with hWF | hWI
        · rw [hWF] at hlaw hsh_pos ⊢
          set k := (geodesicBetween F V)⁻¹
          have hkF : k • F = UpperHalfPlane.I := inv_geodesicBetween_smul_left F V
          have hkV : k • V = geodesicLine 1 (dist F V) := inv_geodesicBetween_smul_right F V
          have hFV_pos : 0 < dist F V := dist_pos.mpr hrt.nonCollinear.ne_bc.symm
          have hF_ns : 1 ≤ Complex.normSq ((k • F : ℍ) : ℂ) := by
            rw [hkF, UpperHalfPlane.coe_I, Complex.normSq_I]
          have hV_ns : 1 ≤ Complex.normSq ((k • V : ℍ) : ℂ) := by
            rw [hkV, geodesicLine_one_apply, Complex.normSq_apply]
            simp only [zero_mul, zero_add]
            have : 1 ≤ Real.exp (dist F V) := Real.one_le_exp hFV_pos.le
            nlinarith
          have hI_ns : 1 ≤ Complex.normSq ((k • I : ℍ) : ℂ) := by
            have h90' : interiorAngle UpperHalfPlane.I (geodesicLine 1 (dist F V)) (k • I) =
              π / 2 := by
              rw [← hkF, ← hkV, interiorAngle_smul k hrt.nonCollinear.ne_bc.symm
                  hrt.nonCollinear.ne_ac.symm, interiorAngle_comm]
              exact hrt.right_angle
            have hlaw' :=
              cosh_dist_law_of_cosines ((hrt.nonCollinear.rotate.rotate.swap_right).smul k)
            rw [hkF, hkV, h90', Real.cos_pi_div_two, mul_zero, sub_zero] at hlaw'
            rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist',
              UpperHalfPlane.cosh_dist'] at hlaw'
            simp only [geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
              UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_sub, sub_zero, neg_sq,
              zero_pow two_ne_zero, zero_add, one_pow, mul_one] at hlaw'
            have hne_exp : Real.exp (dist F V) ^ 2 - 1 ≠ 0 := by
              have : 1 < Real.exp (dist F V) := Real.one_lt_exp_iff.mpr hFV_pos
              nlinarith
            have hns : Complex.normSq ((k • I : ℍ) : ℂ) =
                (k • I : ℍ).re ^ 2 + (k • I : ℍ).im ^ 2 := by
              rw [Complex.normSq_apply, coe_re, coe_im]; ring
            rw [hns]
            field_simp [(k • I : ℍ).im_pos.ne', (Real.exp_pos (dist F V)).ne'] at hlaw'
            have hfac : (Real.exp (dist F V) ^ 2 - 1) *
                ((k • I : ℍ).re ^ 2 + (k • I : ℍ).im ^ 2 - 1) = 0 := by
              linear_combination -hlaw'
            have h0 := (mul_eq_zero.mp hfac).resolve_left hne_exp
            linarith
          have hkx_ns : 1 ≤ Complex.normSq ((k • x : ℍ) : ℂ) := by
            have hkx_tri : k • x ∈ triangle (k • I) (k • V) (k • F) := by
              rw [← smul_triangle k hrt.nonCollinear.ne_ab hrt.nonCollinear.ne_bc
                hrt.nonCollinear.ne_ac.symm]
              exact Set.smul_mem_smul_set hx
            have hp : parabolaMap (k • x) ∈
                convexHull ℝ ({parabolaMap (k • I), parabolaMap (k • V),
                  parabolaMap (k • F)} : Set ℂ) := by
              rw [← parabolaMap_image_triangle (hrt.nonCollinear.smul k)]
              exact ⟨k • x, hkx_tri, rfl⟩
            have hcv : Convex ℝ {w : ℂ | 1 ≤ w.im} := by
              intro a ha b hb s t hs ht hst
              simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
                add_zero] at ha hb ⊢
              nlinarith
            have hsub : convexHull ℝ ({parabolaMap (k • I), parabolaMap (k • V),
                parabolaMap (k • F)} : Set ℂ) ⊆ {w : ℂ | 1 ≤ w.im} := by
              refine convexHull_min ?_ hcv
              intro w hw
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with rfl | rfl | rfl <;>
                simp [parabolaMap_im, hI_ns, hV_ns, hF_ns]
            simpa [parabolaMap_im] using hsub hp
          have hch_le : Real.cosh (dist V x) ≤
              Real.cosh (dist F V) * Real.cosh (dist F x) := by
            rw [← (isometry_smul ℍ k).dist_eq V x, ← (isometry_smul ℍ k).dist_eq F x,
              hkF, hkV, UpperHalfPlane.cosh_dist' (geodesicLine 1 (dist F V)) (k • x),
              UpperHalfPlane.cosh_dist' UpperHalfPlane.I (k • x), Real.cosh_eq,
              Real.exp_neg]
            simp only [geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
              UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_sub, neg_sq, one_pow, mul_one]
            have hns : (k • x : ℍ).re ^ 2 + (k • x : ℍ).im ^ 2 =
                Complex.normSq ((k • x : ℍ) : ℂ) := by
              rw [Complex.normSq_apply, coe_re, coe_im]; ring
            have h1lt : 1 < Real.exp (dist F V) := Real.one_lt_exp_iff.mpr hFV_pos
            have hE_pos : 0 < Real.exp (dist F V) := Real.exp_pos _
            have him_pos : 0 < (k • x : ℍ).im := (k • x : ℍ).im_pos
            rw [← sub_nonneg]
            have hrew : (Real.exp (dist F V) + (Real.exp (dist F V))⁻¹) / 2 *
                  (((k • x : ℍ).re ^ 2 + 1 + (k • x : ℍ).im ^ 2) / (2 * (k • x : ℍ).im)) -
                ((k • x : ℍ).re ^ 2 + Real.exp (dist F V) ^ 2 + (k • x : ℍ).im ^ 2) /
                  (2 * Real.exp (dist F V) * (k • x : ℍ).im) =
                (Real.exp (dist F V) ^ 2 - 1) *
                  (((k • x : ℍ).re ^ 2 + (k • x : ℍ).im ^ 2) - 1) /
                  (4 * Real.exp (dist F V) * (k • x : ℍ).im) := by
              field_simp [hE_pos.ne', him_pos.ne']; ring
            rw [hrew, hns]
            have hE2 : 0 ≤ Real.exp (dist F V) ^ 2 - 1 :=
              sub_nonneg.mpr (one_le_pow₀ h1lt.le)
            have hN2 : 0 ≤ Complex.normSq ((k • x : ℍ) : ℂ) - 1 :=
              sub_nonneg.mpr hkx_ns
            exact div_nonneg (mul_nonneg hE2 hN2)
              (mul_nonneg (mul_nonneg (by norm_num) hE_pos.le) him_pos.le)
          have hmul_pos : 0 < Real.sinh (dist F V) * Real.sinh (dist F x) := hsh_pos
          have hcos_eq : Real.sinh (dist F V) * Real.sinh (dist F x) *
              Real.cos (interiorAngle F V x) =
              Real.cosh (dist F V) * Real.cosh (dist F x) - Real.cosh (dist V x) := by
            linarith [hlaw]
          have hprod_nn : 0 ≤ Real.sinh (dist F V) * Real.sinh (dist F x) *
              Real.cos (interiorAngle F V x) := by linarith
          exact nonneg_of_mul_nonneg_right hprod_nn hmul_pos
        · rw [hWI] at hlaw hsh_pos ⊢
          have hu_le_I : dist V u ≤ dist V I := by
            have hF_le : dist V F ≤ dist V I := by
              have hpyth := cosh_hypotenuse_right_triangle hrt
              have hch : Real.cosh (dist V F) ≤ Real.cosh (dist V I) := by
                rw [dist_comm V I, dist_comm V F, hpyth]
                have h1 : 1 ≤ Real.cosh (dist F I) := Real.one_le_cosh _
                nlinarith [Real.cosh_pos (dist F V)]
              by_contra hgt'; push Not at hgt'
              exact (cosh_strictMonoOn_nonneg dist_nonneg hgt').not_ge hch
            have hsub := geodesicSegment_subset_closedBall
              (Metric.mem_closedBall.mpr (le_rfl : dist I V ≤ dist I V))
              (Metric.mem_closedBall.mpr (by
                rw [dist_comm F V, dist_comm I V]; exact hF_le))
              hu_IF
            rw [Metric.mem_closedBall, dist_comm u V, dist_comm I V] at hsub
            exact hsub
          have hch_le : Real.cosh (dist V x) ≤
              Real.cosh (dist I V) * Real.cosh (dist I x) := by
            have h1 : Real.cosh (dist V x) ≤ Real.cosh (dist I V) := by
              rw [dist_comm I V]
              exact cosh_le_cosh_of_nonneg dist_nonneg (hx_le_u.trans hu_le_I)
            have h2 : 1 ≤ Real.cosh (dist I x) := Real.one_le_cosh _
            nlinarith [Real.cosh_pos (dist I V)]
          nlinarith
      by_contra hgt'; push Not at hgt'
      have hneg : Real.cos (interiorAngle W V x) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt'
          (by linarith [interiorAngle_le_pi W V x, Real.pi_pos])
      linarith
    linarith

/-- Helper for `exists_two_sides_exp_close_of_mem_triangle`: in a hyperbolic right triangle
`IsRightTriangleH I V F` whose short leg `dist I F = r` satisfies `exp r * sinh r < 1`, every
point `x ∈ triangle I V F` lies within distance `exp (-dist x I)` of both sides `V F` and `I V`. -/
private theorem right_triangle_sides_exp_close {I V F x : ℍ} {r : ℝ}
    (hrt : IsRightTriangleH I V F) (hdF : dist I F = r)
    (hexp_sinh_lt1 : Real.exp r * Real.sinh r < 1)
    (hx : x ∈ triangle I V F) :
    Metric.infDist x (geodesicSegment V F) ≤ Real.exp (-dist x I) ∧
      Metric.infDist x (geodesicSegment I V) ≤ Real.exp (-dist x I) := by
  have hu_ex : ∃ u ∈ geodesicSegment I F, x ∈ geodesicSegment V u := by
    have hx' : parabolaMap x ∈
        convexHull ℝ ({parabolaMap I, parabolaMap V, parabolaMap F} : Set ℂ) := by
      rw [← parabolaMap_image_triangle hrt.nonCollinear]; exact ⟨x, hx, rfl⟩
    obtain ⟨wI, wV, wF, hwI, hwV, hwF, hwsum, heq⟩ := (mem_convexHull_triple_iff _ _ _ _).mp hx'
    by_cases hIF0 : wI + wF = 0
    · have hwI0 : wI = 0 := by linarith
      have hwF0 : wF = 0 := by linarith
      have hwV1 : wV = 1 := by linarith
      rw [hwI0, hwF0, hwV1, zero_smul, zero_smul, zero_add, add_zero, one_smul] at heq
      have hxV : x = V := (parabolaMap_injective heq).symm
      exact ⟨I, left_mem_geodesicSegment I F, hxV ▸ left_mem_geodesicSegment V I⟩
    · have hIF_pos : 0 < wI + wF := lt_of_le_of_ne (by linarith) (Ne.symm hIF0)
      have hy : (wI / (wI + wF)) • parabolaMap I + (wF / (wI + wF)) • parabolaMap F ∈
          parabolaMap '' geodesicSegment I F := by
        rw [parabolaMap_image_geodesicSegment]
        exact ⟨wI / (wI + wF), wF / (wI + wF), div_nonneg hwI hIF_pos.le,
          div_nonneg hwF hIF_pos.le, by rw [← add_div, div_self hIF_pos.ne'], rfl⟩
      rcases hy with ⟨u, hu, hu_eq⟩
      refine ⟨u, hu, ?_⟩
      have hseg : parabolaMap x ∈ parabolaMap '' geodesicSegment V u := by
        rw [parabolaMap_image_geodesicSegment]
        refine ⟨wV, wI + wF, hwV, hIF_pos.le, by linarith, ?_⟩
        rw [hu_eq, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hIF_pos.ne',
          mul_div_cancel₀ _ hIF_pos.ne', ← heq]
        module
      rcases hseg with ⟨x', hx', hxx'⟩
      rwa [← parabolaMap_injective hxx']
  obtain ⟨u, hu_IF, hx_Vu⟩ := hu_ex
  have hside_close : ∀ {W : ℍ}, W = F ∨ W = I →
      Metric.infDist x (geodesicSegment V W) ≤ Real.exp (-dist x I) := by
    intro W hW
    set g := geodesicBetween V W
    have hu_line : Metric.infDist u (Set.range (geodesicLine g)) ≤ r := by
      rcases hW with hWF | hWI
      · dsimp only [g]; rw [hWF]
        calc Metric.infDist u (Set.range (geodesicLine (geodesicBetween V F)))
            ≤ dist u F := Metric.infDist_le_dist_of_mem
              (mem_range_geodesicLine_geodesicBetween_right V F)
          _ ≤ dist I F := by
              rw [mem_geodesicSegment_iff] at hu_IF
              rcases hu_IF with ⟨s, ⟨hs0, hsd⟩, rfl⟩
              conv_lhs => arg 2; rw [← geodesicLine_geodesicBetween_dist I F]
              rw [dist_geodesicLine, abs_of_nonpos (sub_nonpos.mpr hsd), neg_sub]
              linarith
          _ = r := hdF
      · dsimp only [g]; rw [hWI]
        calc Metric.infDist u (Set.range (geodesicLine (geodesicBetween V I)))
            ≤ dist u I := Metric.infDist_le_dist_of_mem
              (mem_range_geodesicLine_geodesicBetween_right V I)
          _ ≤ dist I F := by
              rw [mem_geodesicSegment_iff] at hu_IF
              rcases hu_IF with ⟨s, ⟨hs0, hsd⟩, rfl⟩
              have h0 : I = geodesicLine (geodesicBetween I F) 0 :=
                (geodesicLine_geodesicBetween_zero I F).symm
              rw [dist_comm]
              calc dist I (geodesicLine (geodesicBetween I F) s)
                  = dist (geodesicLine (geodesicBetween I F) 0)
                      (geodesicLine (geodesicBetween I F) s) := congrArg (fun a ↦ dist a _) h0
                _ = s := by rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs0]
                _ ≤ dist I F := hsd
          _ = r := hdF
    have hdecay := sinh_infDist_geodesicLine_le_exp_of_mem_geodesicSegment
      (mem_range_geodesicLine_geodesicBetween_left V W) hx_Vu
    have hdist_xu : dist x I - r ≤ dist x u := by
      have huI : dist u I ≤ r := by
        rw [mem_geodesicSegment_iff] at hu_IF
        rcases hu_IF with ⟨s, ⟨hs0, hsd⟩, rfl⟩
        have h0 : I = geodesicLine (geodesicBetween I F) 0 :=
          (geodesicLine_geodesicBetween_zero I F).symm
        rw [dist_comm]
        calc dist I (geodesicLine (geodesicBetween I F) s)
            = dist (geodesicLine (geodesicBetween I F) 0)
                (geodesicLine (geodesicBetween I F) s) := congrArg (fun a ↦ dist a _) h0
          _ = s := by rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_nonneg hs0]
          _ ≤ dist I F := hsd
          _ = r := hdF
      linarith [dist_triangle x u I]
    have hx_line : Metric.infDist x (Set.range (geodesicLine g)) ≤ Real.exp (-dist x I) := by
      have h1 : Metric.infDist x (Set.range (geodesicLine g)) ≤
          Real.sinh (Metric.infDist x (Set.range (geodesicLine g))) := by
        have hf : MonotoneOn (fun t ↦ Real.sinh t - t) (Set.Ici 0) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
          intro t _
          have hd : HasDerivAt (fun s ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
            (Real.hasDerivAt_sinh t).fun_sub (hasDerivAt_id t)
          rw [hd.deriv, sub_nonneg]; exact Real.one_le_cosh t
        have h0 : 0 ≤ Real.sinh (Metric.infDist x (Set.range (geodesicLine g))) -
            Metric.infDist x (Set.range (geodesicLine g)) := by
          simpa using hf (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
            Metric.infDist_nonneg Metric.infDist_nonneg
        linarith
      have h2 : Real.exp (-dist x u) ≤ Real.exp (-dist x I) * Real.exp r := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h3 : Real.sinh (Metric.infDist u (Set.range (geodesicLine g))) ≤ Real.sinh r :=
        Real.sinh_le_sinh.mpr hu_line
      have h4 : Real.exp (-dist x u) * Real.sinh (Metric.infDist u (Set.range (geodesicLine g))) ≤
          Real.exp (-dist x I) * (Real.exp r * Real.sinh r) := by
        have := mul_le_mul h2 h3 (Real.sinh_nonneg_iff.mpr Metric.infDist_nonneg) (by positivity)
        linarith
      have h5 : Real.exp (-dist x I) * (Real.exp r * Real.sinh r) ≤ Real.exp (-dist x I) := by
        nlinarith [Real.exp_pos (-dist x I), hexp_sinh_lt1]
      exact h1.trans (hdecay.trans (h4.trans h5))
    obtain ⟨tH, hinf_H, _, hperp_H⟩ := exists_foot_geodesicLine g x
    have hH_on_seg : geodesicLine g tH ∈ geodesicSegment V W :=
      (mem_geodesicSegment_iff V W _).mpr ⟨tH,
        ⟨right_triangle_foot_nonneg hrt hx hu_IF hx_Vu hW hinf_H hperp_H,
         right_triangle_foot_le_dist hrt hx hu_IF hx_Vu hW hinf_H hperp_H⟩, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hH_on_seg).trans (hinf_H ▸ hx_line)
  exact ⟨hside_close (Or.inl rfl), geodesicSegment_comm I V ▸ hside_close (Or.inr rfl)⟩

/-- **Exponential closeness to two sides of a hyperbolic triangle** (used in Theorem 5): for any
non-collinear hyperbolic triangle `A B C` with inscribed circle `IsIncircle A B C I r` and any
point `p ∈ triangle A B C`, at least two of the three geodesic sides of `triangle A B C` lie within
hyperbolic distance `5 * Real.exp (-dist p I)` of `p`. -/
theorem exists_two_sides_exp_close_of_mem_triangle {A B C I : ℍ} {r : ℝ}
    (hnc : NonCollinearH A B C) (hinc : IsIncircle A B C I r) {p : ℍ} (hp : p ∈ triangle A B C) :
    (Metric.infDist p (geodesicSegment A B) ≤ 5 * Real.exp (-dist p I) ∧
      Metric.infDist p (geodesicSegment C A) ≤ 5 * Real.exp (-dist p I)) ∨
    (Metric.infDist p (geodesicSegment B C) ≤ 5 * Real.exp (-dist p I) ∧
      Metric.infDist p (geodesicSegment A B) ≤ 5 * Real.exp (-dist p I)) ∨
    (Metric.infDist p (geodesicSegment C A) ≤ 5 * Real.exp (-dist p I) ∧
      Metric.infDist p (geodesicSegment B C) ≤ 5 * Real.exp (-dist p I)) := by
  obtain ⟨Fc, Fa, Fb, hFc, hFa, hFb, hdFc, hdFa, hdFb,
    hrtAFc, hrtBFc, hrtBFa, hrtCFa, hrtCFb, hrtAFb⟩ := incircle_feet hnc hinc
  have hr_lt : r < Real.log (Real.sqrt 3) := inradius_lt_log_sqrt_three hnc hinc
  -- Key product bound: `exp r * sinh r < 1`!
  have hexp_sinh_lt1 : Real.exp r * Real.sinh r < 1 := by
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)
    have her : Real.exp r < Real.sqrt 3 := by
      rw [← Real.exp_log h3]; exact Real.exp_strictMono hr_lt
    have hsr : Real.sinh r < 1 / Real.sqrt 3 := by
      have hlog : Real.sinh (Real.log (Real.sqrt 3)) = 1 / Real.sqrt 3 := by
        rw [Real.sinh_eq, Real.exp_neg, Real.exp_log h3]
        have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        field_simp [h3.ne']; linarith
      rw [← hlog]; exact Real.sinh_strictMono hr_lt
    have hmul := mul_lt_mul'' her hsr (Real.exp_pos r).le
      (Real.sinh_nonneg_iff.mpr hinc.radius_pos.le)
    rwa [mul_one_div_cancel h3.ne'] at hmul
  -- Helper: in a right triangle `IsRightTriangleH I V F` (`dist I F = r`), for any
  -- `p ∈ triangle I V F`, `infDist p (geodesicSegment V F) ≤ exp (-dist p I)` AND
  -- `infDist p (geodesicSegment I V) ≤ exp (-dist p I)`!
  have hrt_close : ∀ {V F : ℍ}, IsRightTriangleH I V F → dist I F = r →
      ∀ {x : ℍ}, x ∈ triangle I V F →
        Metric.infDist x (geodesicSegment V F) ≤ Real.exp (-dist x I) ∧
        Metric.infDist x (geodesicSegment I V) ≤ Real.exp (-dist x I) :=
    fun hrt hdF _ hx ↦ right_triangle_sides_exp_close hrt hdF hexp_sinh_lt1 hx
  -- Helper: from `p ∈ triangle I V F1` (with `F1` on side `V U`, `F2` on side `V W`), deduce
  -- BOTH `infDist p (seg V F1) ≤ exp (-dist p I)` AND `infDist p (seg V F2) ≤ 3 * exp (-dist p I)`!
  have hcorner : ∀ {V F1 F2 : ℍ},
      IsRightTriangleH I V F1 → IsRightTriangleH I V F2 →
      dist I F1 = r → dist I F2 = r →
      p ∈ triangle I V F1 →
      Metric.infDist p (geodesicSegment V F1) ≤ 5 * Real.exp (-dist p I) ∧
        Metric.infDist p (geodesicSegment V F2) ≤ 5 * Real.exp (-dist p I) := by
    intro V F1 F2 hrt1 hrt2 hd1 hd2 hp1
    obtain ⟨hVF1, hIV⟩ := hrt_close hrt1 hd1 hp1
    refine ⟨by linarith [Real.exp_pos (-dist p I)], ?_⟩
    by_cases hpI : dist p I < 1
    · -- Close to `I`: `infDist p (seg V F2) ≤ dist p F2 ≤ dist p I + r < 1 + 0.6 < 5 * exp (-1)`.
      have hr06 : r < 0.6 := by
        have h3 : Real.sqrt 3 < Real.exp 0.6 := by
          have h1 : (3 : ℝ) < Real.exp 1.2 := by
            have h := Real.sum_le_exp_of_nonneg (x := (1.2 : ℝ)) (by norm_num) 4
            simp [Finset.sum_range_succ, Nat.factorial] at h
            linarith
          rw [Real.sqrt_lt' (Real.exp_pos 0.6)]
          have hsq : Real.exp 0.6 ^ 2 = Real.exp 1.2 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        exact hr_lt.trans ((Real.log_lt_iff_lt_exp (Real.sqrt_pos.mpr (by norm_num))).mpr h3)
      have hinf_F2 : Metric.infDist p (geodesicSegment V F2) ≤ dist p F2 :=
        Metric.infDist_le_dist_of_mem (right_mem_geodesicSegment V F2)
      have hdist_F2 : dist p F2 < 1.6 := by linarith [dist_triangle p I F2, hd2]
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h5e : (1.6 : ℝ) ≤ 5 * Real.exp (-1) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos 1)]
        nlinarith
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-dist p I) := Real.exp_le_exp.mpr (by linarith)
      linarith
    · push Not at hpI
      -- Far from `I` (`dist p I ≥ 1`): project onto `I V` (`dist p w ≤ exp (-dist p I) ≤ 1/2`),
      -- so `exp (-dist w I) ≤ exp (1/2) * exp (-dist p I) ≤ 2 * exp (-dist p I)`.
      have hcomp : IsCompact (geodesicSegment I V) := by
        have h1 : IsCompact (parabolaMap '' geodesicSegment I V) := by
          rw [parabolaMap_image_geodesicSegment, ← convexHull_pair]
          exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
        exact isOpenEmbedding_parabolaMap.isInducing.isCompact_iff.mpr h1
      obtain ⟨w, hw_seg, hpw_eq⟩ := hcomp.exists_infDist_eq_dist
        ⟨I, left_mem_geodesicSegment I V⟩ p
      have hpw : dist p w ≤ Real.exp (-dist p I) := hpw_eq ▸ hIV
      have hw_tri2 : w ∈ triangle I V F2 :=
        geodesicSegment_subset_triangle (left_mem_triangle I V F2)
          ((triangle_rotate I V F2) ▸ left_mem_triangle V F2 I) hw_seg
      have hw_VF2 := (hrt_close hrt2 hd2 hw_tri2).1
      have hdist_wI : dist p I - Real.exp (-dist p I) ≤ dist w I := by
        linarith [dist_triangle p w I]
      have hexp_w : Real.exp (-dist w I) ≤ 2 * Real.exp (-dist p I) := by
        have hle_half : Real.exp (-dist p I) ≤ (1 : ℝ) / 2 := by
          have h1 : Real.exp (-dist p I) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h3 : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
            rw [Real.exp_neg, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) h2
          exact h1.trans h3
        have hexp_half : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
          have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
        have hstep : Real.exp (-dist w I) ≤
          Real.exp (-dist p I) * Real.exp (Real.exp (-dist p I)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hstep2 : Real.exp (Real.exp (-dist p I)) ≤ 2 :=
          (Real.exp_le_exp.mpr hle_half).trans hexp_half
        nlinarith [Real.exp_pos (-dist p I)]
      have htri_inf : Metric.infDist p (geodesicSegment V F2) ≤
          dist p w + Metric.infDist w (geodesicSegment V F2) := by
        rw [add_comm]
        exact Metric.infDist_le_infDist_add_dist
      linarith [Real.exp_pos (-dist p I)]
  -- Apply `triangle_subset_six_right_triangles`!
  have hI_tri : I ∈ triangle A B C :=
    hinc.subset_triangle (Metric.mem_closedBall.mpr (by simp [hinc.radius_pos.le]))
  have hcov := triangle_subset_six_right_triangles hnc hI_tri
    (mem_openGeodesicSegment_iff.mp hFc).1 (mem_openGeodesicSegment_iff.mp hFa).1
    (mem_openGeodesicSegment_iff.mp hFb).1
    hrtAFc.nonCollinear hrtBFc.nonCollinear hrtBFa.nonCollinear
    hrtCFa.nonCollinear hrtCFb.nonCollinear hrtAFb.nonCollinear hp
  have hsub_seg : ∀ {X Y F : ℍ}, F ∈ geodesicSegment X Y →
      geodesicSegment X F ⊆ geodesicSegment X Y := by
    intro X Y F hF u hu
    have h1 : parabolaMap u ∈ segment ℝ (parabolaMap X) (parabolaMap F) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨u, hu, rfl⟩
    have h2 : parabolaMap F ∈ segment ℝ (parabolaMap X) (parabolaMap Y) := by
      rw [← parabolaMap_image_geodesicSegment]; exact ⟨F, hF, rfl⟩
    have h3 : parabolaMap u ∈ segment ℝ (parabolaMap X) (parabolaMap Y) :=
      (convex_segment (parabolaMap X) (parabolaMap Y)).segment_subset
        (left_mem_segment ℝ _ _) h2 h1
    rw [← parabolaMap_image_geodesicSegment] at h3
    rcases h3 with ⟨u', hu', heq⟩
    rwa [← parabolaMap_injective heq]
  have hFc_seg := (mem_openGeodesicSegment_iff.mp hFc).1
  have hFa_seg := (mem_openGeodesicSegment_iff.mp hFa).1
  have hFb_seg := (mem_openGeodesicSegment_iff.mp hFb).1
  rcases hcov with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · -- `p ∈ triangle I A Fc`
    obtain ⟨hA1, hA2⟩ := hcorner hrtAFc hrtAFb hdFc hdFb h1
    left
    exact ⟨(Metric.infDist_le_infDist_of_subset (hsub_seg hFc_seg)
        ⟨A, left_mem_geodesicSegment A Fc⟩).trans hA1,
      (Metric.infDist_le_infDist_of_subset (geodesicSegment_comm A C ▸
        hsub_seg (geodesicSegment_comm C A ▸ hFb_seg))
        ⟨A, left_mem_geodesicSegment A Fb⟩).trans hA2⟩
  · -- `p ∈ triangle I B Fc`
    obtain ⟨hB1, hB2⟩ := hcorner hrtBFc hrtBFa hdFc hdFa h2
    right; left
    exact ⟨(Metric.infDist_le_infDist_of_subset (hsub_seg hFa_seg)
        ⟨B, left_mem_geodesicSegment B Fa⟩).trans hB2,
      (Metric.infDist_le_infDist_of_subset (geodesicSegment_comm B A ▸
        hsub_seg (geodesicSegment_comm A B ▸ hFc_seg))
        ⟨B, left_mem_geodesicSegment B Fc⟩).trans hB1⟩
  · -- `p ∈ triangle I B Fa`
    obtain ⟨hB1, hB2⟩ := hcorner hrtBFa hrtBFc hdFa hdFc h3
    right; left
    exact ⟨(Metric.infDist_le_infDist_of_subset (hsub_seg hFa_seg)
        ⟨B, left_mem_geodesicSegment B Fa⟩).trans hB1,
      (Metric.infDist_le_infDist_of_subset (geodesicSegment_comm B A ▸
        hsub_seg (geodesicSegment_comm A B ▸ hFc_seg))
        ⟨B, left_mem_geodesicSegment B Fc⟩).trans hB2⟩
  · -- `p ∈ triangle I C Fa`
    obtain ⟨hC1, hC2⟩ := hcorner hrtCFa hrtCFb hdFa hdFb h4
    right; right
    exact ⟨(Metric.infDist_le_infDist_of_subset (hsub_seg hFb_seg)
        ⟨C, left_mem_geodesicSegment C Fb⟩).trans hC2,
      (Metric.infDist_le_infDist_of_subset (geodesicSegment_comm C B ▸
        hsub_seg (geodesicSegment_comm B C ▸ hFa_seg))
        ⟨C, left_mem_geodesicSegment C Fa⟩).trans hC1⟩
  · -- `p ∈ triangle I C Fb`
    obtain ⟨hC1, hC2⟩ := hcorner hrtCFb hrtCFa hdFb hdFa h5
    right; right
    exact ⟨(Metric.infDist_le_infDist_of_subset (hsub_seg hFb_seg)
        ⟨C, left_mem_geodesicSegment C Fb⟩).trans hC1,
      (Metric.infDist_le_infDist_of_subset (geodesicSegment_comm C B ▸
        hsub_seg (geodesicSegment_comm B C ▸ hFa_seg))
        ⟨C, left_mem_geodesicSegment C Fa⟩).trans hC2⟩
  · -- `p ∈ triangle I A Fb`
    obtain ⟨hA1, hA2⟩ := hcorner hrtAFb hrtAFc hdFb hdFc h6
    left
    exact ⟨(Metric.infDist_le_infDist_of_subset (hsub_seg hFc_seg)
        ⟨A, left_mem_geodesicSegment A Fc⟩).trans hA2,
      (Metric.infDist_le_infDist_of_subset (geodesicSegment_comm A C ▸
        hsub_seg (geodesicSegment_comm C A ▸ hFb_seg))
        ⟨A, left_mem_geodesicSegment A Fb⟩).trans hA1⟩

/-- **Hyperbolic triangle shell packing lemma** (used in Theorems 3, 4, and 5): if `S : Finset ℍ`
is a set of `c`-separated points (`c > 0`) lying within distance `ρ ≥ 0` of a hyperbolic triangle
`triangle A B C` with incenter `I`, and all points of `S` lie in the shell
`k ≤ dist x I ≤ k + 1` (for any `k : ℝ`, `0 ≤ k`), then
`(S.card : ℝ) * sinh (c / 6) ^ 2 ≤ 6 * sinh ((2.2 + 2 * ρ + c / 3) / 2) ^ 2`. -/
theorem card_triangle_shell_le {A B C I : ℍ} {r ρ c k : ℝ}
    (hnc : NonCollinearH A B C) (hinc : IsIncircle A B C I r)
    (hρ : 0 ≤ ρ) (hc : 0 < c) (_hk : 0 ≤ k)
    {S : Finset ℍ}
    (hnear : ∀ x ∈ S, ∃ p ∈ triangle A B C, dist x p ≤ ρ)
    (hshell : ∀ x ∈ S, k ≤ dist x I ∧ dist x I ≤ k + 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c ≤ dist x y) :
    (S.card : ℝ) * Real.sinh (c / 6) ^ 2 ≤
      6 * Real.sinh ((2.2 + 2 * ρ + c / 3) / 2) ^ 2 := by
  obtain ⟨Fc, Fa, Fb, hFc, hFa, hFb, hdFc, hdFa, hdFb,
    hrtAFc, hrtBFc, hrtBFa, hrtCFa, hrtCFb, hrtAFb⟩ := incircle_feet hnc hinc
  have hr_lt : r < Real.log (Real.sqrt 3) := inradius_lt_log_sqrt_three hnc hinc
  -- `log √3 < 0.6` (since `√3 < 1.8 < e^{0.6}`, or `3 < e^{1.2}` since `1 + 1.2 + 0.72 + 0.288 =
  -- 3.208 > 3`!)
  have hr_lt06 : r < 0.6 := by
    have h3 : Real.sqrt 3 < Real.exp 0.6 := by
      have h1 : (3 : ℝ) < Real.exp 1.2 := by
        have h := Real.sum_le_exp_of_nonneg (x := (1.2 : ℝ)) (by norm_num) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      rw [Real.sqrt_lt' (Real.exp_pos 0.6)]
      have hsq : Real.exp 0.6 ^ 2 = Real.exp 1.2 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlog : Real.log (Real.sqrt 3) < 0.6 :=
      (Real.log_lt_iff_lt_exp (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))).mpr h3
    linarith
  -- Every `p ∈ triangle A B C` lies in one of the 6 right triangles, hence within distance `r <
  -- 0.6`
  -- of one of the 3 geodesic lines `L_A = range (geodesicLine (geodesicBetween I A))`, `L_B`,
  -- `L_C`!
  have hI_tri : I ∈ triangle A B C :=
    hinc.subset_triangle (Metric.mem_closedBall.mpr (by simp [hinc.radius_pos.le]))
  have hnear_axis : ∀ p ∈ triangle A B C,
      Metric.infDist p (Set.range (geodesicLine (geodesicBetween I A))) ≤ r ∨
      Metric.infDist p (Set.range (geodesicLine (geodesicBetween I B))) ≤ r ∨
      Metric.infDist p (Set.range (geodesicLine (geodesicBetween I C))) ≤ r := by
    intro p hp
    have htri_axis : ∀ {V F : ℍ}, NonCollinearH I V F → dist I F = r → p ∈ triangle I V F →
        Metric.infDist p (Set.range (geodesicLine (geodesicBetween I V))) ≤ r := by
      intro V F hncVF hdF hpVF
      have hcv : Convex ℝ (parabolaMap '' {z : ℍ | Metric.infDist z
          (Set.range (geodesicLine (geodesicBetween I V))) ≤ r}) := by
        rw [convex_iff_segment_subset]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ w hw
        rw [← parabolaMap_image_geodesicSegment] at hw
        rcases hw with ⟨u, hu, rfl⟩
        exact ⟨u, infDist_geodesicLine_le_of_mem_geodesicSegment _ hinc.radius_pos.le ha hb hu, rfl⟩
      have hpts : ({parabolaMap I, parabolaMap V, parabolaMap F} : Set ℂ) ⊆
          parabolaMap '' {z : ℍ | Metric.infDist z
            (Set.range (geodesicLine (geodesicBetween I V))) ≤ r} := by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨I, by
            change Metric.infDist I (Set.range (geodesicLine (geodesicBetween I V))) ≤ r
            rw [Metric.infDist_zero_of_mem (mem_range_geodesicLine_geodesicBetween_left I V)]
            exact hinc.radius_pos.le, rfl⟩
        · exact ⟨V, by
            change Metric.infDist V (Set.range (geodesicLine (geodesicBetween I V))) ≤ r
            rw [Metric.infDist_zero_of_mem (mem_range_geodesicLine_geodesicBetween_right I V)]
            exact hinc.radius_pos.le, rfl⟩
        · exact ⟨F, (Metric.infDist_le_dist_of_mem
            (mem_range_geodesicLine_geodesicBetween_left I V)).trans
            (by rw [dist_comm, hdF]), rfl⟩
      have hpp : parabolaMap p ∈ convexHull ℝ ({parabolaMap I, parabolaMap V,
        parabolaMap F} : Set ℂ) := by
        rw [← parabolaMap_image_triangle hncVF]; exact ⟨p, hpVF, rfl⟩
      rcases convexHull_min hpts hcv hpp with ⟨p', hp', heq⟩
      rwa [← parabolaMap_injective heq]
    have hcov := triangle_subset_six_right_triangles hnc hI_tri
      (mem_openGeodesicSegment_iff.mp hFc).1 (mem_openGeodesicSegment_iff.mp hFa).1
      (mem_openGeodesicSegment_iff.mp hFb).1
      hrtAFc.nonCollinear hrtBFc.nonCollinear hrtBFa.nonCollinear
      hrtCFa.nonCollinear hrtCFb.nonCollinear hrtAFb.nonCollinear hp
    rcases hcov with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · exact Or.inl (htri_axis hrtAFc.nonCollinear hdFc h1)
    · exact Or.inr (Or.inl (htri_axis hrtBFc.nonCollinear hdFc h2))
    · exact Or.inr (Or.inl (htri_axis hrtBFa.nonCollinear hdFa h3))
    · exact Or.inr (Or.inr (htri_axis hrtCFa.nonCollinear hdFa h4))
    · exact Or.inr (Or.inr (htri_axis hrtCFb.nonCollinear hdFb h5))
    · exact Or.inl (htri_axis hrtAFb.nonCollinear hdFb h6)
  -- Cover `S` by 6 balls of radius `R = 2.2 + 2 * ρ` centered at
  -- `geodesicLine (geodesicBetween I V) (±k)` for `V ∈ {A, B, C}`.
  set R : ℝ := 2.2 + 2 * ρ
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; linarith
  set c1 := geodesicLine (geodesicBetween I A) k
  set c2 := geodesicLine (geodesicBetween I A) (-k)
  set c3 := geodesicLine (geodesicBetween I B) k
  set c4 := geodesicLine (geodesicBetween I B) (-k)
  set c5 := geodesicLine (geodesicBetween I C) k
  set c6 := geodesicLine (geodesicBetween I C) (-k)
  have hcover_one : ∀ {V x p : ℍ},
      dist x p ≤ ρ → k ≤ dist x I → dist x I ≤ k + 1 →
      Metric.infDist p (Set.range (geodesicLine (geodesicBetween I V))) ≤ r →
      x ∈ Metric.closedBall (geodesicLine (geodesicBetween I V) k) R ∨
        x ∈ Metric.closedBall (geodesicLine (geodesicBetween I V) (-k)) R := by
    intro V x p hxp hklo hkhi hpL
    obtain ⟨t₀, hinf_eq, _, _⟩ := exists_foot_geodesicLine (geodesicBetween I V) p
    have hdp : dist p (geodesicLine (geodesicBetween I V) t₀) ≤ r := hinf_eq ▸ hpL
    have ht0_dist : dist I (geodesicLine (geodesicBetween I V) t₀) = |t₀| := by
      have h0 : I = geodesicLine (geodesicBetween I V) 0 :=
        (geodesicLine_geodesicBetween_zero I V).symm
      calc dist I (geodesicLine (geodesicBetween I V) t₀)
          = dist (geodesicLine (geodesicBetween I V) 0) (geodesicLine (geodesicBetween I V) t₀) :=
            congrArg (fun a ↦ dist a _) h0
        _ = |t₀| := by rw [dist_geodesicLine, zero_sub, abs_neg]
    have habs_lo : k - ρ - r ≤ |t₀| := by
      have h1 : dist x I ≤ dist x p + dist p (geodesicLine (geodesicBetween I V) t₀) +
          dist (geodesicLine (geodesicBetween I V) t₀) I := by
        linarith [dist_triangle x p I, dist_triangle p (geodesicLine (geodesicBetween I V) t₀) I]
      rw [dist_comm (geodesicLine (geodesicBetween I V) t₀) I, ht0_dist] at h1
      linarith
    have habs_hi : |t₀| ≤ k + 1 + ρ + r := by
      have h1 : dist I (geodesicLine (geodesicBetween I V) t₀) ≤
          dist I x + dist x p + dist p (geodesicLine (geodesicBetween I V) t₀) := by
        linarith [dist_triangle I x (geodesicLine (geodesicBetween I V) t₀),
          dist_triangle x p (geodesicLine (geodesicBetween I V) t₀)]
      rw [ht0_dist, dist_comm I x] at h1
      linarith
    rcases le_total 0 t₀ with hnn | hnp
    · left
      rw [abs_of_nonneg hnn] at habs_lo habs_hi
      rw [Metric.mem_closedBall]
      have h1 : dist x (geodesicLine (geodesicBetween I V) k) ≤
          dist x p + dist p (geodesicLine (geodesicBetween I V) t₀) +
          dist (geodesicLine (geodesicBetween I V) t₀) (geodesicLine (geodesicBetween I V) k) := by
        linarith [dist_triangle x p (geodesicLine (geodesicBetween I V) k),
          dist_triangle p (geodesicLine (geodesicBetween I V) t₀)
            (geodesicLine (geodesicBetween I V) k)]
      rw [dist_geodesicLine] at h1
      have hdiff : |t₀ - k| ≤ 1 + ρ + r := abs_le.mpr ⟨by linarith, by linarith⟩
      dsimp only [R]; linarith
    · right
      rw [abs_of_nonpos hnp] at habs_lo habs_hi
      rw [Metric.mem_closedBall]
      have h1 : dist x (geodesicLine (geodesicBetween I V) (-k)) ≤
          dist x p + dist p (geodesicLine (geodesicBetween I V) t₀) +
          dist (geodesicLine (geodesicBetween I V) t₀)
            (geodesicLine (geodesicBetween I V) (-k)) := by
        linarith [dist_triangle x p (geodesicLine (geodesicBetween I V) (-k)),
          dist_triangle p (geodesicLine (geodesicBetween I V) t₀)
            (geodesicLine (geodesicBetween I V) (-k))]
      rw [dist_geodesicLine] at h1
      have hdiff : |t₀ - (-k)| ≤ 1 + ρ + r := abs_le.mpr ⟨by linarith, by linarith⟩
      dsimp only [R]; linarith
  classical
  let B : Fin 6 → ℍ := ![c1, c2, c3, c4, c5, c6]
  let Si : Fin 6 → Finset ℍ := fun i ↦ S.filter (fun x ↦ x ∈ Metric.closedBall (B i) R)
  have hS_sub : S ⊆ Finset.univ.biUnion Si := by
    intro x hx
    rw [Finset.mem_biUnion]
    obtain ⟨p, hp_tri, hxp⟩ := hnear x hx
    obtain ⟨hklo, hkhi⟩ := hshell x hx
    rcases hnear_axis p hp_tri with hA | hB | hC
    · rcases hcover_one hxp hklo hkhi hA with h | h
      · exact ⟨0, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, h⟩⟩
      · exact ⟨1, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, h⟩⟩
    · rcases hcover_one hxp hklo hkhi hB with h | h
      · exact ⟨2, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, h⟩⟩
      · exact ⟨3, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, h⟩⟩
    · rcases hcover_one hxp hklo hkhi hC with h | h
      · exact ⟨4, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, h⟩⟩
      · exact ⟨5, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, h⟩⟩
  have hcard_le : (S.card : ℝ) ≤ ∑ i : Fin 6, ((Si i).card : ℝ) := by
    have hnat : S.card ≤ ∑ i : Fin 6, (Si i).card :=
      (Finset.card_le_card hS_sub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have heach : ∀ i : Fin 6,
      ((Si i).card : ℝ) * Real.sinh (c / 6) ^ 2 ≤ Real.sinh ((R + c / 3) / 2) ^ 2 := fun i ↦
    card_le_of_subset_closedBall_of_pairwise_dist hR_nonneg hc
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun x hx y hy hxy ↦ hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
  have hsum : (∑ i : Fin 6, ((Si i).card : ℝ)) * Real.sinh (c / 6) ^ 2 ≤
      6 * Real.sinh ((R + c / 3) / 2) ^ 2 := by
    rw [Finset.sum_mul]
    calc ∑ i : Fin 6, ((Si i).card : ℝ) * Real.sinh (c / 6) ^ 2
        ≤ ∑ _i : Fin 6, Real.sinh ((R + c / 3) / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ heach i
      _ = 6 * Real.sinh ((R + c / 3) / 2) ^ 2 := by simp
  have hmul : (S.card : ℝ) * Real.sinh (c / 6) ^ 2 ≤
      (∑ i : Fin 6, ((Si i).card : ℝ)) * Real.sinh (c / 6) ^ 2 :=
    mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
  exact hmul.trans hsum

end Papers.arxiv_2108_07441
