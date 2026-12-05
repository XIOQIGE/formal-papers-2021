module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rezki Chemlal, "A note on combining chaotic
   dynamical systems using the fuzzy logic XOR operator", arXiv:2101.00053,
   https://arxiv.org/abs/2101.00053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00053.IntervalDynamics
public import Papers.arxiv_2101_00053.XorExamples

/-!
# Worked-Example Fidelity Lemmas and Chaotic Table Entry (`L xor S`)

This module formalizes the remaining Section 3.1 worked-example fidelity lemmas and the chaotic
numerical-table pair `mapXor Dynamics.fullLogisticMap invertedTentMap` (`L xor S`) from Section 3.2
of Chemlal's paper on combining chaotic interval maps via fuzzy logic XOR, using standard Lean
axioms.

## Main declarations

- **Worked-example fidelity lemmas**: `ex1CombinedMap_approx_fixedPt_ne`,
  `isPointTransitive_invertedTentMapIcc`.
- **Logistic XOR inverted tent (`L xor S`, table: Chaotic)**:
  `mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc`,
  `continuous_mapXor_fullLogisticMap_invertedTentMap`,
  `continuousOn_mapXor_fullLogisticMap_invertedTentMap_unitIcc`,
  `mapXor_fullLogisticMap_invertedTentMap_one_sub`,
  `image_mapXor_fullLogisticMap_invertedTentMap_unitIcc`,
  `isTopologicallyExactOn_mapXor_fullLogisticMap_invertedTentMap`,
  `isTopologicallyMixingOn_mapXor_fullLogisticMap_invertedTentMap`,
  `isTopologicallyTransitiveOn_mapXor_fullLogisticMap_invertedTentMap`,
  `isMetricDevaneyChaoticOn_mapXor_fullLogisticMap_invertedTentMap`.
-/

public section

namespace Papers.arxiv_2101_00053

open Filter Function Set
open scoped Topology

/-! ### 1. Worked-example fidelity lemmas -/

section WorkedExampleFidelity

/-- For the logistic--tent fuzzy XOR map with parameter $r = 39 / 10$, the decimal rounding
$23 / 100$ of the exact attracting fixed point $3 / 13$ is not itself a fixed point. -/
theorem ex1CombinedMap_approx_fixedPt_ne :
    ex1CombinedMap (39 / 10) (23 / 100) ≠ 23 / 100 := by
  rw [ex1CombinedMap_eq_of_mem_Icc_zero_nineteen_div_thirtynine ⟨by norm_num, by norm_num⟩]
  norm_num

/-- The inverted tent map `invertedTentMapIcc` on $[0, 1]$ is point-transitive (admits a point
with a dense forward orbit). -/
theorem isPointTransitive_invertedTentMapIcc :
    Dynamics.IsPointTransitive invertedTentMapIcc :=
  ((prop1_devaney_iff_pointTransitive_Icc zero_lt_one).mp
    isMetricDevaneyChaotic_invertedTentMapIcc).2

end WorkedExampleFidelity

/-! ### 2. Logistic map XOR inverted tent map (`Chaotic`) -/

section LogisticXorInvertedTent

private noncomputable def logisticInvTentBreak : ℝ := (3 - Real.sqrt 5) / 4

private lemma logisticInvTentBreak_pos : 0 < logisticInvTentBreak := by
  have hlt : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  dsimp [logisticInvTentBreak]; linarith

private lemma logisticInvTentBreak_lt_quarter : logisticInvTentBreak < 1 / 4 := by
  have hgt : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  dsimp [logisticInvTentBreak]; linarith

private lemma logisticInvTentBreak_le_half : logisticInvTentBreak ≤ 1 / 2 :=
  logisticInvTentBreak_lt_quarter.le.trans (by norm_num)

private lemma logisticInvTentBreak_le_one : logisticInvTentBreak ≤ 1 :=
  logisticInvTentBreak_lt_quarter.le.trans (by norm_num)

private lemma logisticInvTentBreak_eq :
    4 * logisticInvTentBreak ^ 2 - 6 * logisticInvTentBreak + 1 = 0 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hid :
      4 * logisticInvTentBreak ^ 2 - 6 * logisticInvTentBreak + 1 =
        (Real.sqrt 5 ^ 2 - 5) / 4 := by
    dsimp [logisticInvTentBreak]; ring
  rw [hid, hsq]; norm_num

/-- `mapXor Dynamics.fullLogisticMap invertedTentMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc :
    MapsTo (mapXor Dynamics.fullLogisticMap invertedTentMap) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_unitIcc_self
    Dynamics.mapsTo_fullLogisticMap_unitInterval mapsTo_invertedTentMap_unitIcc

/-- `mapXor Dynamics.fullLogisticMap invertedTentMap` is continuous on $\mathbb{R}$. -/
theorem continuous_mapXor_fullLogisticMap_invertedTentMap :
    Continuous (mapXor Dynamics.fullLogisticMap invertedTentMap) :=
  continuous_mapXor Dynamics.continuous_fullLogisticMap continuous_invertedTentMap

/-- `mapXor Dynamics.fullLogisticMap invertedTentMap` is continuous on $[0, 1]$. -/
theorem continuousOn_mapXor_fullLogisticMap_invertedTentMap_unitIcc :
    ContinuousOn (mapXor Dynamics.fullLogisticMap invertedTentMap) (Icc 0 1) :=
  continuous_mapXor_fullLogisticMap_invertedTentMap.continuousOn

/-- Symmetry across $x = 1 / 2$ of `mapXor Dynamics.fullLogisticMap invertedTentMap`. -/
theorem mapXor_fullLogisticMap_invertedTentMap_one_sub (x : ℝ) :
    mapXor Dynamics.fullLogisticMap invertedTentMap (1 - x) =
      mapXor Dynamics.fullLogisticMap invertedTentMap x := by
  rw [mapXor_eq_abs_sub, mapXor_eq_abs_sub, Dynamics.fullLogisticMap_one_sub,
    invertedTentMap_apply, invertedTentMap_apply,
    show 2 * (1 - x) - 1 = -(2 * x - 1) by ring, abs_neg]

private lemma image_Icc_one_sub_logisticInvTent (a b : ℝ) :
    mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc (1 - b) (1 - a) =
      mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc a b := by
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      by rw [← mapXor_fullLogisticMap_invertedTentMap_one_sub]; congr 1; ring⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨1 - x, ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      mapXor_fullLogisticMap_invertedTentMap_one_sub x⟩

private lemma logisticInvTent_sub_eq (x : ℝ) :
    Dynamics.fullLogisticMap x - (1 - 2 * x) =
      (x - logisticInvTentBreak) * (6 - 4 * (x + logisticInvTentBreak)) := by
  have := logisticInvTentBreak_eq
  rw [Dynamics.fullLogisticMap_apply]
  linarith [show (x - logisticInvTentBreak) * (6 - 4 * (x + logisticInvTentBreak)) =
    -4 * x ^ 2 + 6 * x + (4 * logisticInvTentBreak ^ 2 - 6 * logisticInvTentBreak) by ring]

private lemma logisticInvTent_eq_left {x : ℝ} (hx1 : x ≤ logisticInvTentBreak) :
    mapXor Dynamics.fullLogisticMap invertedTentMap x = 1 - 6 * x + 4 * x ^ 2 := by
  have hx_half : x ≤ 1 / 2 := hx1.trans logisticInvTentBreak_le_half
  have hS : invertedTentMap x = 1 - 2 * x := by
    rw [invertedTentMap_apply, abs_of_nonpos (by linarith)]; ring
  have hnonpos : Dynamics.fullLogisticMap x - (1 - 2 * x) ≤ 0 := by
    rw [logisticInvTent_sub_eq]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx1)
      (by linarith [hx1, logisticInvTentBreak_lt_quarter])
  rw [mapXor_eq_abs_sub, hS, abs_of_nonpos hnonpos, Dynamics.fullLogisticMap_apply]; ring

private lemma logisticInvTent_eq_mid {x : ℝ} (hx1 : logisticInvTentBreak ≤ x)
    (hx_half : x ≤ 1 / 2) :
    mapXor Dynamics.fullLogisticMap invertedTentMap x = 6 * x - 4 * x ^ 2 - 1 := by
  have hS : invertedTentMap x = 1 - 2 * x := by
    rw [invertedTentMap_apply, abs_of_nonpos (by linarith)]; ring
  have hnonneg : 0 ≤ Dynamics.fullLogisticMap x - (1 - 2 * x) := by
    rw [logisticInvTent_sub_eq]
    exact mul_nonneg (sub_nonneg.mpr hx1) (by linarith [hx_half, logisticInvTentBreak_lt_quarter])
  rw [mapXor_eq_abs_sub, hS, abs_of_nonneg hnonneg, Dynamics.fullLogisticMap_apply]; ring

private lemma logisticInvTent_zero :
    mapXor Dynamics.fullLogisticMap invertedTentMap 0 = 1 := by
  rw [logisticInvTent_eq_left logisticInvTentBreak_pos.le]; norm_num

private lemma logisticInvTent_break :
    mapXor Dynamics.fullLogisticMap invertedTentMap logisticInvTentBreak = 0 := by
  rw [logisticInvTent_eq_left le_rfl]; linarith [logisticInvTentBreak_eq]

private lemma logisticInvTent_half :
    mapXor Dynamics.fullLogisticMap invertedTentMap (1 / 2) = 1 := by
  rw [logisticInvTent_eq_mid logisticInvTentBreak_le_half le_rfl]; norm_num

private lemma logisticInvTent_image_branch0 :
    mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc 0 logisticInvTentBreak = Icc 0 1 :=
  Subset.antisymm
    ((mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc.mono_left
      (Icc_subset_Icc le_rfl logisticInvTentBreak_le_one)).image_subset)
    (Dynamics.intervalCovers_of_ge_of_ge logisticInvTentBreak_pos.le zero_le_one
      continuous_mapXor_fullLogisticMap_invertedTentMap.continuousOn
      logisticInvTent_break.le logisticInvTent_zero.ge).subset_image

private lemma logisticInvTent_image_branch1 :
    mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc logisticInvTentBreak (1 / 2) =
      Icc 0 1 :=
  Subset.antisymm
    ((mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc.mono_left
      (Icc_subset_Icc logisticInvTentBreak_pos.le (by norm_num))).image_subset)
    (Dynamics.intervalCovers_of_le_of_le logisticInvTentBreak_le_half zero_le_one
      continuous_mapXor_fullLogisticMap_invertedTentMap.continuousOn
      logisticInvTent_break.le logisticInvTent_half.ge).subset_image

private lemma logisticInvTent_image_branch3 :
    mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc (1 - logisticInvTentBreak) 1 =
      Icc 0 1 := by
  rw [show Icc (1 - logisticInvTentBreak) 1 = Icc (1 - logisticInvTentBreak) (1 - 0) by norm_num,
    image_Icc_one_sub_logisticInvTent]
  exact logisticInvTent_image_branch0

/-- `mapXor Dynamics.fullLogisticMap invertedTentMap` maps $[0, 1]$ surjectively onto $[0, 1]$. -/
theorem image_mapXor_fullLogisticMap_invertedTentMap_unitIcc :
    mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc 0 1 = Icc 0 1 := by
  refine Subset.antisymm mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc.image_subset ?_
  calc
    Icc (0 : ℝ) 1
        = mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc 0 logisticInvTentBreak :=
          logisticInvTent_image_branch0.symm
    _ ⊆ mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc 0 1 :=
          image_mono (Icc_subset_Icc_right logisticInvTentBreak_le_one)

private lemma logisticInvTent_expand_left {u v : ℝ} (huv : u ≤ v)
    (hv : v ≤ logisticInvTentBreak) :
    4 * (v - u) ≤
      mapXor Dynamics.fullLogisticMap invertedTentMap u -
        mapXor Dynamics.fullLogisticMap invertedTentMap v ∧
      Icc (mapXor Dynamics.fullLogisticMap invertedTentMap v)
        (mapXor Dynamics.fullLogisticMap invertedTentMap u) ⊆
        mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc u v := by
  have h4 :
      4 * (v - u) ≤
        mapXor Dynamics.fullLogisticMap invertedTentMap u -
          mapXor Dynamics.fullLogisticMap invertedTentMap v := by
    rw [logisticInvTent_eq_left (huv.trans hv), logisticInvTent_eq_left hv,
      show (1 - 6 * u + 4 * u ^ 2) - (1 - 6 * v + 4 * v ^ 2) =
        (6 - 4 * (u + v)) * (v - u) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [huv, hv, logisticInvTentBreak_lt_quarter])
      (sub_nonneg.mpr huv)
  have hle :
      mapXor Dynamics.fullLogisticMap invertedTentMap v ≤
        mapXor Dynamics.fullLogisticMap invertedTentMap u := by
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr huv)]
  exact ⟨h4, (Dynamics.intervalCovers_of_ge_of_ge huv hle
    continuous_mapXor_fullLogisticMap_invertedTentMap.continuousOn le_rfl le_rfl).subset_image⟩

private lemma logisticInvTent_expand_mid {u v : ℝ} (hu : logisticInvTentBreak ≤ u)
    (huv : u ≤ v) (hv : v ≤ 1 / 2) :
    2 * (v - u) ≤
      mapXor Dynamics.fullLogisticMap invertedTentMap v -
        mapXor Dynamics.fullLogisticMap invertedTentMap u ∧
      Icc (mapXor Dynamics.fullLogisticMap invertedTentMap u)
        (mapXor Dynamics.fullLogisticMap invertedTentMap v) ⊆
        mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc u v := by
  have h2 :
      2 * (v - u) ≤
        mapXor Dynamics.fullLogisticMap invertedTentMap v -
          mapXor Dynamics.fullLogisticMap invertedTentMap u := by
    rw [logisticInvTent_eq_mid hu (huv.trans hv), logisticInvTent_eq_mid (hu.trans huv) hv,
      show (6 * v - 4 * v ^ 2 - 1) - (6 * u - 4 * u ^ 2 - 1) =
        (6 - 4 * (u + v)) * (v - u) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [huv, hv]) (sub_nonneg.mpr huv)
  have hle :
      mapXor Dynamics.fullLogisticMap invertedTentMap u ≤
        mapXor Dynamics.fullLogisticMap invertedTentMap v := by
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr huv)]
  exact ⟨h2, (Dynamics.intervalCovers_of_le_of_le huv hle
    continuous_mapXor_fullLogisticMap_invertedTentMap.continuousOn le_rfl le_rfl).subset_image⟩

private lemma logisticInvTent_two_step_doubling_on_half {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1 / 2) :
    (mapXor Dynamics.fullLogisticMap invertedTentMap)^[2] '' Icc u v = Icc 0 1 ∨
      ∃ k ∈ ({1, 2} : Set ℕ), ∃ a' b' : ℝ, 0 ≤ a' ∧ b' ≤ 1 ∧ 2 * (v - u) ≤ b' - a' ∧
        Icc a' b' ⊆ (mapXor Dynamics.fullLogisticMap invertedTentMap)^[k] '' Icc u v := by
  have hmap := mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc
  rcases le_total v logisticInvTentBreak with hvx | hxv
  · obtain ⟨h4, hsub⟩ := logisticInvTent_expand_left huv.le hvx
    exact Or.inr ⟨1, Or.inl rfl, _, _, (hmap ⟨hu0.trans huv.le, hv.trans (by norm_num)⟩).1,
      (hmap ⟨hu0, (huv.le.trans hv).trans (by norm_num)⟩).2, by linarith,
      by simpa only [Function.iterate_one] using hsub⟩
  · rcases le_total logisticInvTentBreak u with hxu | hux
    · obtain ⟨h2, hsub⟩ := logisticInvTent_expand_mid hxu huv.le hv
      exact Or.inr ⟨1, Or.inl rfl, _, _, (hmap ⟨hu0, (huv.le.trans hv).trans (by norm_num)⟩).1,
        (hmap ⟨hu0.trans huv.le, hv.trans (by norm_num)⟩).2, h2,
        by simpa only [Function.iterate_one] using hsub⟩
    · rcases le_total (v - logisticInvTentBreak) (logisticInvTentBreak - u) with hhalf | hhalf
      · obtain ⟨h4, hsub⟩ := logisticInvTent_expand_left hux le_rfl
        rw [logisticInvTent_break] at h4 hsub
        exact Or.inr ⟨1, Or.inl rfl, 0, _, le_rfl,
          (hmap ⟨hu0, hux.trans logisticInvTentBreak_le_one⟩).2, by linarith,
          by simpa only [Function.iterate_one] using
              hsub.trans (image_mono (Icc_subset_Icc_right hxv))⟩
      · obtain ⟨h2, hsub⟩ := logisticInvTent_expand_mid le_rfl hxv hv
        have hmv := hmap ⟨hu0.trans huv.le, hv.trans (by norm_num)⟩
        rw [logisticInvTent_break] at h2 hsub
        have hsub0 := hsub.trans (image_mono (Icc_subset_Icc_left hux))
        rcases le_total logisticInvTentBreak (mapXor Dynamics.fullLogisticMap invertedTentMap v)
          with hhv | hhv
        · left
          refine Subset.antisymm ((hmap.iterate 2).mono_left
            (Icc_subset_Icc hu0 (hv.trans (by norm_num)))).image_subset ?_
          rw [Function.iterate_succ', Function.iterate_one, image_comp,
            ← logisticInvTent_image_branch0]
          exact image_mono ((Icc_subset_Icc_right hhv).trans hsub0)
        · obtain ⟨h4, hsub2⟩ := logisticInvTent_expand_left hmv.1 hhv
          rw [logisticInvTent_zero] at h4 hsub2
          refine Or.inr ⟨2, Or.inr rfl, _, 1, (hmap hmv).1, le_rfl, by linarith, ?_⟩
          rw [Function.iterate_succ', Function.iterate_one, image_comp]
          exact hsub2.trans (image_mono hsub0)

private lemma logisticInvTent_two_step_doubling {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b)
    (hb1 : b ≤ 1) :
    (mapXor Dynamics.fullLogisticMap invertedTentMap)^[1] '' Icc a b = Icc 0 1 ∨
      (mapXor Dynamics.fullLogisticMap invertedTentMap)^[2] '' Icc a b = Icc 0 1 ∨
      ∃ k ∈ ({1, 2} : Set ℕ), ∃ a' b' : ℝ, 0 ≤ a' ∧ b' ≤ 1 ∧ 2 * (b - a) ≤ b' - a' ∧
        Icc a' b' ⊆ (mapXor Dynamics.fullLogisticMap invertedTentMap)^[k] '' Icc a b := by
  have hmap := mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc
  rcases le_total b (1 / 2) with hb_half | hb_half
  · rcases logisticInvTent_two_step_doubling_on_half ha0 hab hb_half with h2 | h
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h)
  · rcases le_total (1 / 2) a with ha_half | ha_half
    · have himg_eq := image_Icc_one_sub_logisticInvTent a b
      have h2_comp : ∀ s : Set ℝ,
          (mapXor Dynamics.fullLogisticMap invertedTentMap)^[2] '' s =
            mapXor Dynamics.fullLogisticMap invertedTentMap ''
              (mapXor Dynamics.fullLogisticMap invertedTentMap '' s) := fun s ↦ by
        rw [Function.iterate_succ', Function.iterate_one, image_comp]
      have himg2_eq :
          (mapXor Dynamics.fullLogisticMap invertedTentMap)^[2] '' Icc (1 - b) (1 - a) =
            (mapXor Dynamics.fullLogisticMap invertedTentMap)^[2] '' Icc a b := by
        rw [h2_comp, h2_comp, himg_eq]
      have ha'0 : 0 ≤ 1 - b := by linarith
      have hab' : 1 - b < 1 - a := by linarith
      have hb'h : 1 - a ≤ 1 / 2 := by linarith
      rcases logisticInvTent_two_step_doubling_on_half ha'0 hab' hb'h with
          h2 | ⟨k, hk, a', b', ha', hb', hlen, hsub⟩
      · exact Or.inr (Or.inl (himg2_eq ▸ h2))
      · rcases hk with rfl | rfl
        · exact Or.inr (Or.inr ⟨1, Or.inl rfl, a', b', ha', hb', by linarith,
            by simpa only [Function.iterate_one, himg_eq] using hsub⟩)
        · exact Or.inr (Or.inr ⟨2, Or.inr rfl, a', b', ha', hb', by linarith, himg2_eq ▸ hsub⟩)
    · have hhalf_step :
          ∀ {u : ℝ}, 0 ≤ u → u < 1 / 2 → b - a ≤ 2 * (1 / 2 - u) →
            mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc u (1 / 2) ⊆
              mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc a b →
            (mapXor Dynamics.fullLogisticMap invertedTentMap)^[1] '' Icc a b = Icc 0 1 ∨
              (mapXor Dynamics.fullLogisticMap invertedTentMap)^[2] '' Icc a b = Icc 0 1 ∨
              ∃ k ∈ ({1, 2} : Set ℕ), ∃ a' b' : ℝ, 0 ≤ a' ∧ b' ≤ 1 ∧ 2 * (b - a) ≤ b' - a' ∧
                Icc a' b' ⊆ (mapXor Dynamics.fullLogisticMap invertedTentMap)^[k] '' Icc a b := by
        intro u hu0 huh hlen himg
        rcases le_total u logisticInvTentBreak with hux | hxu
        · left
          refine Subset.antisymm
            ((hmap.iterate 1).mono_left (Icc_subset_Icc ha0 hb1)).image_subset ?_
          rw [Function.iterate_one, ← logisticInvTent_image_branch1]
          exact (image_mono (Icc_subset_Icc_left hux)).trans himg
        · obtain ⟨h2, hsub1⟩ := logisticInvTent_expand_mid hxu huh.le le_rfl
          have hmu := hmap ⟨hu0, huh.le.trans (by norm_num)⟩
          rw [logisticInvTent_half] at h2 hsub1
          have hsub_u1 := hsub1.trans himg
          rcases le_total (mapXor Dynamics.fullLogisticMap invertedTentMap u)
              (1 - logisticInvTentBreak) with hhu | hhu
          · right; left
            refine Subset.antisymm
              ((hmap.iterate 2).mono_left (Icc_subset_Icc ha0 hb1)).image_subset ?_
            rw [Function.iterate_succ', Function.iterate_one, image_comp,
              ← logisticInvTent_image_branch3]
            exact image_mono ((Icc_subset_Icc_left hhu).trans hsub_u1)
          · have hlu0 : 0 ≤ 1 - mapXor Dynamics.fullLogisticMap invertedTentMap u := by
              linarith [hmu.2]
            have hlu1 :
                1 - mapXor Dynamics.fullLogisticMap invertedTentMap u ≤ logisticInvTentBreak := by
              linarith
            obtain ⟨h4, hsub2⟩ := logisticInvTent_expand_left hlu0 hlu1
            rw [logisticInvTent_zero] at h4 hsub2
            have himg_sym :
                mapXor Dynamics.fullLogisticMap invertedTentMap ''
                    Icc 0 (1 - mapXor Dynamics.fullLogisticMap invertedTentMap u) =
                  mapXor Dynamics.fullLogisticMap invertedTentMap ''
                    Icc (mapXor Dynamics.fullLogisticMap invertedTentMap u) 1 := by
              rw [show Icc (mapXor Dynamics.fullLogisticMap invertedTentMap u) 1 =
                  Icc (1 - (1 - mapXor Dynamics.fullLogisticMap invertedTentMap u)) (1 - 0) by
                    congr 1 <;> ring,
                image_Icc_one_sub_logisticInvTent]
            refine Or.inr (Or.inr ⟨2, Or.inr rfl, _, 1,
              (hmap ⟨hlu0, by linarith [hmu.1]⟩).1, le_rfl, by linarith, ?_⟩)
            rw [Function.iterate_succ', Function.iterate_one, image_comp]
            calc
              Icc (mapXor Dynamics.fullLogisticMap invertedTentMap
                    (1 - mapXor Dynamics.fullLogisticMap invertedTentMap u)) 1
                  ⊆ mapXor Dynamics.fullLogisticMap invertedTentMap ''
                      Icc 0 (1 - mapXor Dynamics.fullLogisticMap invertedTentMap u) := hsub2
              _ = mapXor Dynamics.fullLogisticMap invertedTentMap ''
                    Icc (mapXor Dynamics.fullLogisticMap invertedTentMap u) 1 := himg_sym
              _ ⊆ mapXor Dynamics.fullLogisticMap invertedTentMap ''
                    (mapXor Dynamics.fullLogisticMap invertedTentMap '' Icc a b) :=
                  image_mono hsub_u1
      rcases le_total (b - 1 / 2) (1 / 2 - a) with hlen | hlen
      · exact hhalf_step (u := a) ha0 (by linarith) (by linarith)
          (image_mono (Icc_subset_Icc_right hb_half))
      · refine hhalf_step (u := 1 - b) (by linarith) (by linarith) (by linarith) ?_
        rw [show Icc (1 - b) (1 / 2 : ℝ) = Icc (1 - b) (1 - 1 / 2) by congr 1; norm_num,
          image_Icc_one_sub_logisticInvTent]
        exact image_mono (Icc_subset_Icc_left ha_half)

/-- `mapXor Dynamics.fullLogisticMap invertedTentMap` is topologically exact on $[0, 1]$. -/
theorem isTopologicallyExactOn_mapXor_fullLogisticMap_invertedTentMap :
    Dynamics.IsTopologicallyExactOn
      (mapXor Dynamics.fullLogisticMap invertedTentMap) (Icc 0 1) := by
  rw [Dynamics.isTopologicallyExactOn_iff_exists_image_iterate_eq
    mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc]
  rintro U ⟨V, hV_open, rfl⟩ ⟨x₀, hxV, hx01⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open x₀ hxV
  let a₀ : ℝ := max 0 (x₀ - r / 2)
  let b₀ : ℝ := min 1 (x₀ + r / 2)
  have ha₀ : 0 ≤ a₀ := le_max_left _ _
  have hb₀ : b₀ ≤ 1 := min_le_left _ _
  have ha₀b₀ : a₀ < b₀ := by
    dsimp [a₀, b₀]; rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith [hx01.1]⟩, ⟨by linarith [hx01.2], by linarith⟩⟩
  have hsubU : Icc a₀ b₀ ⊆ V ∩ Icc 0 1 := fun y hy ↦ by
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right (0 : ℝ) (x₀ - r / 2)).trans hy.1],
        by linarith [hy.2.trans (min_le_right (1 : ℝ) (x₀ + r / 2))]⟩
    exact ⟨hr_sub hy_ball, ha₀.trans hy.1, hy.2.trans hb₀⟩
  suffices hIcc : ∃ N : ℕ,
      (mapXor Dynamics.fullLogisticMap invertedTentMap)^[N] '' Icc a₀ b₀ = Icc 0 1 by
    obtain ⟨N, hN⟩ := hIcc
    refine ⟨N, Subset.antisymm
      ((mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc.iterate N).mono_left
        inter_subset_right).image_subset ?_⟩
    calc
      Icc (0 : ℝ) 1 = (mapXor Dynamics.fullLogisticMap invertedTentMap)^[N] '' Icc a₀ b₀ := hN.symm
      _ ⊆ (mapXor Dynamics.fullLogisticMap invertedTentMap)^[N] '' (V ∩ Icc 0 1) :=
          image_mono hsubU
  by_contra hno; push Not at hno
  have hfull : ∀ {j k : ℕ} {a b : ℝ},
      Icc a b ⊆ (mapXor Dynamics.fullLogisticMap invertedTentMap)^[k] '' Icc a₀ b₀ →
      (mapXor Dynamics.fullLogisticMap invertedTentMap)^[j] '' Icc a b = Icc 0 1 → False := by
    intro j k a b hsub hj
    apply hno (j + k)
    refine Subset.antisymm
      ((mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc.iterate _).mono_left
        (Icc_subset_Icc ha₀ hb₀)).image_subset ?_
    rw [Function.iterate_add, image_comp, ← hj]; exact image_mono hsub
  have hchain : ∀ m : ℕ, ∃ a b : ℝ, ∃ k : ℕ, 0 ≤ a ∧ b ≤ 1 ∧ (2 : ℝ) ^ m * (b₀ - a₀) ≤ b - a ∧
      Icc a b ⊆ (mapXor Dynamics.fullLogisticMap invertedTentMap)^[k] '' Icc a₀ b₀ := by
    intro m
    induction m with
    | zero => exact ⟨a₀, b₀, 0, ha₀, hb₀, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨a, b, k, ha, hb, hlen, hsub⟩ := ih
      have hab_pos : 0 < b - a :=
        lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) m) (sub_pos.mpr ha₀b₀)) hlen
      rcases logisticInvTent_two_step_doubling ha (sub_pos.mp hab_pos) hb with h1 | h2 |
          ⟨j, _, a', b', ha', hb', hlen2, hsub2⟩
      · exact (hfull hsub h1).elim
      · exact (hfull hsub h2).elim
      · refine ⟨a', b', j + k, ha', hb', ?_, ?_⟩
        · rw [pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left hlen (by norm_num)).trans hlen2
        · rw [Function.iterate_add, image_comp]; exact hsub2.trans (image_mono hsub)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / (b₀ - a₀)) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a, b, _, ha, hb, hlen, _⟩ := hchain m
  have hlt1 : 1 < (2 : ℝ) ^ m * (b₀ - a₀) := by
    have := mul_lt_mul_of_pos_right hm (sub_pos.mpr ha₀b₀)
    rwa [div_mul_cancel₀ _ (sub_pos.mpr ha₀b₀).ne'] at this
  linarith

/-- `mapXor Dynamics.fullLogisticMap invertedTentMap` is topologically mixing on $[0, 1]$. -/
theorem isTopologicallyMixingOn_mapXor_fullLogisticMap_invertedTentMap :
    Dynamics.IsTopologicallyMixingOn
      (mapXor Dynamics.fullLogisticMap invertedTentMap) (Icc 0 1) :=
  isTopologicallyExactOn_mapXor_fullLogisticMap_invertedTentMap.isTopologicallyMixingOn
    image_mapXor_fullLogisticMap_invertedTentMap_unitIcc.symm.subset

/-- `mapXor Dynamics.fullLogisticMap invertedTentMap` is topologically transitive on $[0, 1]$. -/
theorem isTopologicallyTransitiveOn_mapXor_fullLogisticMap_invertedTentMap :
    Dynamics.IsTopologicallyTransitiveOn
      (mapXor Dynamics.fullLogisticMap invertedTentMap) (Icc 0 1) :=
  isTopologicallyMixingOn_mapXor_fullLogisticMap_invertedTentMap.isTopologicallyTransitiveOn

/-- `mapXor Dynamics.fullLogisticMap invertedTentMap` is metric Devaney chaotic on $[0, 1]$,
confirming the chaotic table classification. -/
theorem isMetricDevaneyChaoticOn_mapXor_fullLogisticMap_invertedTentMap :
    Dynamics.IsMetricDevaneyChaoticOn
      (mapXor Dynamics.fullLogisticMap invertedTentMap) (Icc 0 1) :=
  (prop1_devaney_iff_transitiveOn_unitIcc
    mapsTo_mapXor_fullLogisticMap_invertedTentMap_unitIcc).mpr
    ⟨continuousOn_mapXor_fullLogisticMap_invertedTentMap_unitIcc,
      isTopologicallyTransitiveOn_mapXor_fullLogisticMap_invertedTentMap⟩

end LogisticXorInvertedTent

end Papers.arxiv_2101_00053
