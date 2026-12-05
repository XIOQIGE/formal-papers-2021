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

public import PaperLib.Dynamics.Interval.Horseshoe.LiYorke
public import Papers.arxiv_2101_00053.XorExamples
public import Papers.arxiv_2101_00053.XorTableChaotic
public import Papers.arxiv_2101_00053.XorTableNonChaotic

/-!
# Cubic Map XOR Inverted Tent Map (`C xor S`) Table Erratum

This module re-exports `XorTableChaotic` and `XorTableNonChaotic` and formalizes the
counter-classification of `mapXor cubicMap invertedTentMap` (`C xor S`), which Section 3.2 of
Chemlal's paper labels "Non chaotic" but which exhibits an explicit uniformly expanding
two-branch horseshoe, Li--Yorke chaos, positive topological cover entropy ($\ge \log 2$), periodic
points of every minimal period $n \ge 1$, and no proper invariant subinterval or locally Lyapunov
stable fixed point, proved under standard Lean axioms.

## Main declarations

- `mapsTo_mapXor_cubicMap_invertedTentMap_unitIcc`,
  `continuous_mapXor_cubicMap_invertedTentMap`, `image_mapXor_cubicMap_invertedTentMap_unitIcc`,
  `isIntervalHorseshoe_mapXor_cubicMap_invertedTentMap`,
  `isLiYorkeChaoticOn_mapXor_cubicMap_invertedTentMap`,
  `le_coverEntropy_mapXor_cubicMap_invertedTentMap`,
  `exists_minimalPeriod_mapXor_cubicMap_invertedTentMap`,
  `not_exists_proper_invariant_Icc_mapXor_cubicMap_invertedTentMap`,
  `not_exists_stable_fixedPt_mapXor_cubicMap_invertedTentMap`.
-/

public section

namespace Papers.arxiv_2101_00053

open Function Set

/-! ### 4. Cubic map XOR inverted tent map (`C xor S`, table erratum) -/

section CubicXorInvertedTentErratum

/-- `mapXor cubicMap invertedTentMap` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_mapXor_cubicMap_invertedTentMap_unitIcc :
    MapsTo (mapXor cubicMap invertedTentMap) (Icc 0 1) (Icc 0 1) :=
  mapsTo_mapXor_unitIcc_self mapsTo_cubicMap_unitIcc mapsTo_invertedTentMap_unitIcc

/-- `mapXor cubicMap invertedTentMap` is continuous on $\mathbb{R}$. -/
theorem continuous_mapXor_cubicMap_invertedTentMap :
    Continuous (mapXor cubicMap invertedTentMap) :=
  continuous_mapXor continuous_cubicMap continuous_invertedTentMap

private lemma cubicInvTent_zero : mapXor cubicMap invertedTentMap 0 = 1 := by
  rw [mapXor_eq_abs_sub, cubicMap_zero, invertedTentMap_apply]; norm_num
private lemma cubicInvTent_one : mapXor cubicMap invertedTentMap 1 = 0 := by
  rw [mapXor_eq_abs_sub, cubicMap_one, invertedTentMap_apply]; norm_num
private lemma cubicInvTent_one_sixteenth :
    mapXor cubicMap invertedTentMap (1 / 16) = 103 / 256 := by
  rw [mapXor_eq_abs_sub, cubicMap_apply, invertedTentMap_apply]; norm_num
private lemma cubicInvTent_one_ninth : mapXor cubicMap invertedTentMap (1 / 9) = 38 / 729 := by
  rw [mapXor_eq_abs_sub, cubicMap_apply, invertedTentMap_apply]; norm_num
private lemma cubicInvTent_one_eighth : mapXor cubicMap invertedTentMap (1 / 8) = 1 / 32 := by
  rw [mapXor_eq_abs_sub, cubicMap_apply, invertedTentMap_apply]; norm_num
private lemma cubicInvTent_quarter : mapXor cubicMap invertedTentMap (1 / 4) = 1 / 2 := by
  rw [mapXor_eq_abs_sub, cubicMap_quarter, invertedTentMap_apply]; norm_num
private lemma cubicInvTent_seven_twentieths :
    mapXor cubicMap invertedTentMap (7 / 20) = 149 / 250 := by
  rw [mapXor_eq_abs_sub, cubicMap_apply, invertedTentMap_apply]; norm_num
private lemma cubicInvTent_149_250 :
    mapXor cubicMap invertedTentMap (149 / 250) = 133421 / 3906250 := by
  rw [mapXor_eq_abs_sub, cubicMap_apply, invertedTentMap_apply]; norm_num

/-- `mapXor cubicMap invertedTentMap` maps $[0, 1]$ surjectively onto $[0, 1]$. -/
theorem image_mapXor_cubicMap_invertedTentMap_unitIcc :
    mapXor cubicMap invertedTentMap '' Icc 0 1 = Icc 0 1 :=
  Subset.antisymm mapsTo_mapXor_cubicMap_invertedTentMap_unitIcc.image_subset
    (Dynamics.intervalCovers_of_ge_of_ge zero_le_one zero_le_one
      continuous_mapXor_cubicMap_invertedTentMap.continuousOn
      cubicInvTent_one.le cubicInvTent_zero.ge).subset_image

/-- Explicit two-branch topological horseshoe on $[1 / 16, 1 / 9]$ and $[1 / 8, 1 / 4]$ for
`mapXor cubicMap invertedTentMap`, refuting the non-chaotic numerical-table classification. -/
theorem isIntervalHorseshoe_mapXor_cubicMap_invertedTentMap :
    Dynamics.IsIntervalHorseshoe (mapXor cubicMap invertedTentMap)
      (![1 / 16, 1 / 8] : Fin 2 → ℝ) (![1 / 9, 1 / 4] : Fin 2 → ℝ) := by
  rw [Dynamics.isIntervalHorseshoe_iff]
  refine ⟨fun i j hij ↦ ?_, fun _ ↦ continuous_mapXor_cubicMap_invertedTentMap.continuousOn,
      fun i j ↦ ?_⟩
  · match i, j with
    | 0, 0 => exact (hij rfl).elim
    | 1, 1 => exact (hij rfl).elim
    | 0, 1 =>
      exact disjoint_left.mpr fun _ hx1 hx2 ↦ by
        have h1 : _ ≤ (1 / 9 : ℝ) := hx1.2; have h2 : (1 / 8 : ℝ) ≤ _ := hx2.1; linarith
    | 1, 0 =>
      exact disjoint_left.mpr fun _ hx1 hx2 ↦ by
        have h1 : (1 / 8 : ℝ) ≤ _ := hx1.1; have h2 : _ ≤ (1 / 9 : ℝ) := hx2.2; linarith
  · match i, j with
    | 0, 0 =>
      change Dynamics.IntervalCovers (mapXor cubicMap invertedTentMap)
        (1 / 16) (1 / 9) (1 / 16) (1 / 9)
      exact Dynamics.intervalCovers_of_ge_of_ge (by norm_num) (by norm_num)
        continuous_mapXor_cubicMap_invertedTentMap.continuousOn
        (by rw [cubicInvTent_one_ninth]; norm_num) (by rw [cubicInvTent_one_sixteenth]; norm_num)
    | 0, 1 =>
      change Dynamics.IntervalCovers (mapXor cubicMap invertedTentMap)
        (1 / 16) (1 / 9) (1 / 8) (1 / 4)
      exact Dynamics.intervalCovers_of_ge_of_ge (by norm_num) (by norm_num)
        continuous_mapXor_cubicMap_invertedTentMap.continuousOn
        (by rw [cubicInvTent_one_ninth]; norm_num) (by rw [cubicInvTent_one_sixteenth]; norm_num)
    | 1, 0 =>
      change Dynamics.IntervalCovers (mapXor cubicMap invertedTentMap)
        (1 / 8) (1 / 4) (1 / 16) (1 / 9)
      exact Dynamics.intervalCovers_of_le_of_le (by norm_num) (by norm_num)
        continuous_mapXor_cubicMap_invertedTentMap.continuousOn
        (by rw [cubicInvTent_one_eighth]; norm_num) (by rw [cubicInvTent_quarter]; norm_num)
    | 1, 1 =>
      change Dynamics.IntervalCovers (mapXor cubicMap invertedTentMap)
        (1 / 8) (1 / 4) (1 / 8) (1 / 4)
      exact Dynamics.intervalCovers_of_le_of_le (by norm_num) (by norm_num)
        continuous_mapXor_cubicMap_invertedTentMap.continuousOn
        (by rw [cubicInvTent_one_eighth]; norm_num) (by rw [cubicInvTent_quarter]; norm_num)

private lemma cubicInvTent_horseshoe_subset :
    (⋃ i : Fin 2, Icc (![1 / 16, 1 / 8] i) (![1 / 9, 1 / 4] i)) ⊆ Icc (0 : ℝ) 1 := by
  refine iUnion_subset fun i ↦ ?_
  fin_cases i <;> exact Icc_subset_Icc (by norm_num) (by norm_num)

/-- `mapXor cubicMap invertedTentMap` is Li--Yorke chaotic on $[0, 1]$. -/
theorem isLiYorkeChaoticOn_mapXor_cubicMap_invertedTentMap :
    Dynamics.IsLiYorkeChaoticOn (mapXor cubicMap invertedTentMap) (Icc 0 1) :=
  isIntervalHorseshoe_mapXor_cubicMap_invertedTentMap.isLiYorkeChaoticOn
    cubicInvTent_horseshoe_subset

/-- The topological cover entropy of `mapXor cubicMap invertedTentMap` on $[0, 1]$ is at least
$\log 2 > 0$. -/
theorem le_coverEntropy_mapXor_cubicMap_invertedTentMap :
    ((Real.log 2 : ℝ) : EReal) ≤
      Dynamics.coverEntropy (mapXor cubicMap invertedTentMap) (Icc 0 1) := by
  simpa using isIntervalHorseshoe_mapXor_cubicMap_invertedTentMap.le_coverEntropy
    cubicInvTent_horseshoe_subset

/-- By Sharkovskii / symbolic coding on the two-branch horseshoe, `mapXor cubicMap invertedTentMap`
has periodic points in $[0, 1]$ of every minimal period $n \ge 1$. -/
theorem exists_minimalPeriod_mapXor_cubicMap_invertedTentMap {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (mapXor cubicMap invertedTentMap) x = n := by
  obtain ⟨x, hx_cod, hx_per⟩ :=
    isIntervalHorseshoe_mapXor_cubicMap_invertedTentMap.exists_minimalPeriod hn
  obtain ⟨i, hi⟩ := hx_cod 0
  simp only [Function.iterate_zero, id_eq] at hi
  exact ⟨x, cubicInvTent_horseshoe_subset (mem_iUnion.mpr ⟨i, hi⟩), hx_per⟩

private lemma cubicInvTent_sub_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) :
    cubicMap x - invertedTentMap x = 16 * x ^ 3 - 24 * x ^ 2 + 11 * x - 1 := by
  have hS : invertedTentMap x = 1 - 2 * x := by
    rw [invertedTentMap_apply, abs_of_nonpos (by linarith)]; ring
  rw [hS, cubicMap_apply]; ring

private lemma cubicInvTent_poly_mono {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1 / 8) :
    5 * (v - u) ≤
      (16 * v ^ 3 - 24 * v ^ 2 + 11 * v - 1) - (16 * u ^ 3 - 24 * u ^ 2 + 11 * u - 1) := by
  rw [show (16 * v ^ 3 - 24 * v ^ 2 + 11 * v - 1) - (16 * u ^ 3 - 24 * u ^ 2 + 11 * u - 1) =
    (11 - 24 * (u + v) + 16 * (u ^ 2 + u * v + v ^ 2)) * (v - u) by ring]
  have hsq : 0 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr huv)

private lemma cubicInvTent_eq_of_le_ninth {x : ℝ} (hx0 : 0 ≤ x) (hx9 : x ≤ 1 / 9) :
    mapXor cubicMap invertedTentMap x = -(16 * x ^ 3 - 24 * x ^ 2 + 11 * x - 1) := by
  have h5 := cubicInvTent_poly_mono hx0 hx9 (by norm_num)
  have hnonpos : cubicMap x - invertedTentMap x ≤ 0 := by
    rw [cubicInvTent_sub_of_le_half (hx9.trans (by norm_num))]; linarith
  rw [mapXor_eq_abs_sub, abs_of_nonpos hnonpos,
    cubicInvTent_sub_of_le_half (hx9.trans (by norm_num))]

private lemma cubicInvTent_expand_left_ninth {u v : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1 / 9) :
    5 * (v - u) ≤
      |mapXor cubicMap invertedTentMap u - mapXor cubicMap invertedTentMap v| := by
  rw [cubicInvTent_eq_of_le_ninth hu0 (huv.trans hv),
    cubicInvTent_eq_of_le_ninth (hu0.trans huv) hv]
  have h5 := cubicInvTent_poly_mono hu0 huv (hv.trans (by norm_num))
  rw [abs_of_nonneg (by linarith)]; linarith

private lemma cubicInvTent_le_of_mem_ninth_eighth {x : ℝ} (hx9 : 1 / 9 ≤ x) (hx8 : x ≤ 1 / 8) :
    mapXor cubicMap invertedTentMap x ≤ 38 / 729 := by
  have hlo := cubicInvTent_poly_mono (by norm_num) hx9 hx8
  have hhi := cubicInvTent_poly_mono (by linarith : (0 : ℝ) ≤ x) hx8 le_rfl
  rw [mapXor_eq_abs_sub, cubicInvTent_sub_of_le_half (hx8.trans (by norm_num))]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma cubicInvTent_eq_of_mem_eighth_half {x : ℝ} (hx0 : 1 / 8 ≤ x) (hx1 : x ≤ 1 / 2) :
    mapXor cubicMap invertedTentMap x = 1 / 2 + (1 / 2 - x) - 16 * (1 / 2 - x) ^ 3 := by
  have hS : invertedTentMap x = 1 - 2 * x := by
    rw [invertedTentMap_apply, abs_of_nonpos (by linarith)]; ring
  have hdiff : cubicMap x - (1 - 2 * x) = 1 / 2 + (1 / 2 - x) - 16 * (1 / 2 - x) ^ 3 := by
    rw [cubicMap_apply]; ring
  have hpos : 0 ≤ cubicMap x - (1 - 2 * x) := by
    rw [hdiff]
    have hs : 1 / 2 - x ≤ 3 / 8 := by linarith
    have hs0 : 0 ≤ 1 / 2 - x := by linarith
    have hsq : (1 / 2 - x) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by nlinarith
    have hcube : (1 / 2 - x) ^ 3 ≤ (3 / 8 : ℝ) ^ 2 * (1 / 2 - x) := by nlinarith
    nlinarith
  rw [mapXor_eq_abs_sub, hS, abs_of_nonneg hpos, hdiff]

private lemma cubicInvTent_expand_eighth_quarter {u v : ℝ} (hu : 1 / 8 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1 / 4) :
    2 * (v - u) ≤
      mapXor cubicMap invertedTentMap v - mapXor cubicMap invertedTentMap u := by
  rw [cubicInvTent_eq_of_mem_eighth_half hu (huv.trans (hv.trans (by norm_num))),
    cubicInvTent_eq_of_mem_eighth_half (hu.trans huv) (hv.trans (by norm_num)),
    show (1 / 2 + (1 / 2 - v) - 16 * (1 / 2 - v) ^ 3) -
        (1 / 2 + (1 / 2 - u) - 16 * (1 / 2 - u) ^ 3) =
      (16 * ((1 / 2 - v) ^ 2 + (1 / 2 - v) * (1 / 2 - u) + (1 / 2 - u) ^ 2) - 1) *
        (v - u) by ring]
  have ht1 : 1 / 4 ≤ 1 / 2 - v := by linarith
  have ht2 : 1 / 2 - v ≤ 1 / 2 - u := by linarith
  have hsum : 2 ≤ 16 * ((1 / 2 - v) ^ 2 + (1 / 2 - v) * (1 / 2 - u) + (1 / 2 - u) ^ 2) - 1 := by
    nlinarith [ht1, ht2]
  exact mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr huv)

private lemma cubicInvTent_lt_of_half_lt {x : ℝ} (hx0 : 1 / 2 < x) (hx1 : x ≤ 1) :
    mapXor cubicMap invertedTentMap x < x := by
  have hS : invertedTentMap x = 2 * x - 1 := by
    rw [invertedTentMap_apply, abs_of_nonneg (by linarith)]
  have hdiff : cubicMap x - (2 * x - 1) = 16 * (x - 1 / 2) ^ 3 - 5 * (x - 1 / 2) + 1 / 2 := by
    rw [cubicMap_apply]; ring
  rw [mapXor_eq_abs_sub, hS, hdiff, abs_lt]
  have ht0 : 0 < x - 1 / 2 := by linarith
  have ht1 : x - 1 / 2 ≤ 1 / 2 := by linarith
  have hlow : 0 < 16 * (x - 1 / 2) ^ 3 - 4 * (x - 1 / 2) + 1 := by
    rw [show 16 * (x - 1 / 2) ^ 3 - 4 * (x - 1 / 2) + 1 =
      16 * (x - 1 / 2 - 1 / 4) ^ 2 * (x - 1 / 2 + 1 / 2) + (1 / 2 - (x - 1 / 2)) by ring]
    have hsq : 0 ≤ 16 * (x - 1 / 2 - 1 / 4) ^ 2 * (x - 1 / 2 + 1 / 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    rcases eq_or_lt_of_le ht1 with h | h
    · rw [h]; norm_num
    · linarith
  have hup : 16 * (x - 1 / 2) ^ 3 < 6 * (x - 1 / 2) := by
    have hsq : (x - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma cubicInvTent_gt_half_of_quarter_half {x : ℝ} (hx0 : 1 / 4 < x) (hx1 : x < 1 / 2) :
    1 / 2 < mapXor cubicMap invertedTentMap x := by
  rw [cubicInvTent_eq_of_mem_eighth_half (by linarith) hx1.le]
  have hs0 : 0 < 1 / 2 - x := by linarith
  have hs1 : 1 / 2 - x < 1 / 4 := by linarith
  have hsq : 16 * (1 / 2 - x) ^ 2 < 1 := by nlinarith
  nlinarith

private lemma cubicInvTent_half_add_small {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 10) :
    mapXor cubicMap invertedTentMap (1 / 2 + t) = 1 / 2 - t * (5 - 16 * t ^ 2) ∧
      4 * t ≤ 1 / 2 - mapXor cubicMap invertedTentMap (1 / 2 + t) := by
  have hS : invertedTentMap (1 / 2 + t) = 2 * (1 / 2 + t) - 1 := by
    rw [invertedTentMap_apply, abs_of_nonneg (by linarith)]
  have hdiff : cubicMap (1 / 2 + t) - (2 * (1 / 2 + t) - 1) = 1 / 2 - t * (5 - 16 * t ^ 2) := by
    rw [cubicMap_apply]; ring
  have hsq : t ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith
  have heq : mapXor cubicMap invertedTentMap (1 / 2 + t) = 1 / 2 - t * (5 - 16 * t ^ 2) := by
    rw [mapXor_eq_abs_sub, hS, hdiff, abs_of_nonneg (by nlinarith)]
  exact ⟨heq, by rw [heq]; nlinarith⟩

/-- No proper nondegenerate closed subinterval $[a, b] \subsetneq [0, 1]$ ($a < b$) is
forward-invariant under `mapXor cubicMap invertedTentMap`. -/
theorem not_exists_proper_invariant_Icc_mapXor_cubicMap_invertedTentMap :
    ¬ ∃ a b : ℝ, a < b ∧ Icc a b ⊂ Icc (0 : ℝ) 1 ∧
      MapsTo (mapXor cubicMap invertedTentMap) (Icc a b) (Icc a b) := by
  rintro ⟨a, b, hab, hprop, hmaps⟩
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := hprop.1
  have ha0 : 0 ≤ a := (hsub ⟨le_rfl, hab.le⟩).1
  have hb1 : b ≤ 1 := (hsub ⟨hab.le, le_rfl⟩).2
  have hne : a ≠ 0 ∨ b ≠ 1 := by
    by_contra h; push Not at h; exact hprop.2 (by rw [h.1, h.2])
  rcases lt_or_ge (1 / 2) a with ha_half | ha_half
  · exact absurd (hmaps ⟨le_rfl, hab.le⟩).1
      (not_le_of_gt (cubicInvTent_lt_of_half_lt ha_half (hab.le.trans hb1)))
  · rcases lt_or_ge b (1 / 2) with hb_half | hb_half
    · rcases lt_or_ge (1 / 4) b with hb_quarter | hb_quarter
      · rcases le_or_gt a (1 / 4) with ha_q | ha_q
        · have hmem := hmaps ⟨ha_q, hb_quarter.le⟩
          rw [cubicInvTent_quarter] at hmem; linarith [hmem.2, hb_half]
        · exact absurd (hmaps ⟨le_rfl, hab.le⟩).2 (not_le_of_gt
            (hb_half.trans (cubicInvTent_gt_half_of_quarter_half ha_q (hab.trans hb_half))))
      · rcases le_total b (1 / 8) with hb8 | hb8
        · rcases le_total (1 / 9) a with ha9 | ha9
          · linarith [cubicInvTent_le_of_mem_ninth_eighth (ha9.trans hab.le) hb8,
              (hmaps ⟨hab.le, le_rfl⟩).1]
          · rcases le_total b (1 / 9) with hb9 | hb9
            · have h5 := cubicInvTent_expand_left_ninth ha0 hab.le hb9
              have hfa := hmaps ⟨le_rfl, hab.le⟩
              have hfb := hmaps ⟨hab.le, le_rfl⟩
              have hdist :
                  |mapXor cubicMap invertedTentMap a - mapXor cubicMap invertedTentMap b| ≤
                    b - a :=
                abs_sub_le_iff.mpr ⟨by linarith [hfa.2, hfb.1], by linarith [hfa.1, hfb.2]⟩
              linarith
            · have hmem9 := hmaps ⟨ha9, hb9⟩
              rw [cubicInvTent_one_ninth] at hmem9
              have hmem38 := hmaps ⟨hmem9.1, (by norm_num : (38 / 729 : ℝ) ≤ 1 / 9).trans hb9⟩
              have hval : mapXor cubicMap invertedTentMap (38 / 729) = 189664423 / 387420489 := by
                rw [mapXor_eq_abs_sub, cubicMap_apply, invertedTentMap_apply]; norm_num
              rw [hval] at hmem38; linarith [hmem38.2, hb8]
        · rcases le_total (1 / 8) a with ha8 | ha8
          · have h2 := cubicInvTent_expand_eighth_quarter ha8 hab.le hb_quarter
            linarith [(hmaps ⟨le_rfl, hab.le⟩).1, (hmaps ⟨hab.le, le_rfl⟩).2]
          · have hmem8 := hmaps ⟨ha8, hb8⟩
            rw [cubicInvTent_one_eighth] at hmem8
            have hmem32 := hmaps hmem8
            have hval : mapXor cubicMap invertedTentMap (1 / 32) = 1391 / 2048 := by
              rw [mapXor_eq_abs_sub, cubicMap_apply, invertedTentMap_apply]; norm_num
            rw [hval] at hmem32; linarith [hmem32.2, hb_quarter]
    · have ha_lt_half : a < 1 / 2 := by
        rcases eq_or_lt_of_le ha_half with rfl | h
        · set t : ℝ := min (b - 1 / 2) (1 / 10) with ht_def
          have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
          have htmem : 1 / 2 + t ∈ Icc (1 / 2 : ℝ) b :=
            ⟨by linarith, by linarith [min_le_left (b - 1 / 2) (1 / 10)]⟩
          linarith [(cubicInvTent_half_add_small ht0.le (min_le_right _ _)).2, (hmaps htmem).1]
        · exact h
      have hhalf_lt_b : 1 / 2 < b := by
        rcases eq_or_lt_of_le hb_half with rfl | h
        · set s : ℝ := min (1 / 2 - a) (1 / 5) with hs_def
          have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
          have hgt := cubicInvTent_gt_half_of_quarter_half (x := 1 / 2 - s)
            (by linarith [min_le_right (1 / 2 - a) (1 / 5)]) (by linarith)
          have hsmem : 1 / 2 - s ∈ Icc a (1 / 2 : ℝ) :=
            ⟨by linarith [min_le_left (1 / 2 - a) (1 / 5)], by linarith⟩
          linarith [(hmaps hsmem).2]
        · exact h
      have ha_le_7_20 : a ≤ 7 / 20 := by
        by_contra hgt; push Not at hgt
        set s : ℝ := 1 / 2 - a with hs_def
        have hs0 : 0 < s := by linarith
        have hcsa : mapXor cubicMap invertedTentMap a = 1 / 2 + s - 16 * s ^ 3 := by
          simpa only [hs_def] using cubicInvTent_eq_of_mem_eighth_half (by linarith) ha_lt_half.le
        have hs_sq : s ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := by nlinarith
        have hlo : 1 / 2 + (16 / 25) * s ≤ mapXor cubicMap invertedTentMap a := by
          rw [hcsa]; nlinarith
        have hfa := hmaps ⟨le_rfl, hab.le⟩
        have h4 := (cubicInvTent_half_add_small
          (mul_nonneg (by norm_num) hs0.le) (by linarith : (16 / 25 : ℝ) * s ≤ 1 / 10)).2
        have hm_pt : 1 / 2 + (16 / 25 : ℝ) * s ∈ Icc a b := ⟨by linarith, by linarith [hfa.2]⟩
        linarith [(hmaps hm_pt).1]
      have h149 : 149 / 250 ∈ Icc a b := by
        rw [← cubicInvTent_seven_twentieths]; exact hmaps ⟨ha_le_7_20, by linarith⟩
      have h133 : 133421 / 3906250 ∈ Icc a b := by
        rw [← cubicInvTent_149_250]; exact hmaps h149
      have h19_sub : Icc (1 / 9 : ℝ) (1 / 8) ⊆ Icc a b :=
        Icc_subset_Icc (h133.1.trans (by norm_num)) (by linarith [h149.2])
      have hc19 : cubicMap (1 / 9) - invertedTentMap (1 / 9) < 0 := by
        rw [cubicMap_apply, invertedTentMap_apply]; norm_num
      have hc18 : 0 < cubicMap (1 / 8) - invertedTentMap (1 / 8) := by
        rw [cubicMap_apply, invertedTentMap_apply]; norm_num
      obtain ⟨z1, hz1, hz1_eq⟩ := (Dynamics.intervalCovers_of_le_of_le (by norm_num) le_rfl
        (continuous_cubicMap.sub continuous_invertedTentMap).continuousOn
        hc19.le hc18.le).subset_image ⟨le_rfl, le_rfl⟩
      have hfz1 : mapXor cubicMap invertedTentMap z1 = 0 := by
        change cubicMap z1 - invertedTentMap z1 = 0 at hz1_eq
        rw [mapXor_eq_abs_sub, hz1_eq, abs_zero]
      have ha_zero : a = 0 := le_antisymm (by rw [← hfz1]; exact (hmaps (h19_sub hz1)).1) ha0
      have hb_one : b = 1 :=
        le_antisymm hb1
          (by rw [← cubicInvTent_zero]; exact (hmaps ⟨ha_zero.le, ha0.trans hab.le⟩).2)
      exact hne.elim (fun h ↦ h ha_zero) (fun h ↦ h hb_one)

private lemma not_lyapunovStableIn_of_expand_Ioo {f : ℝ → ℝ} {a b p lam : ℝ} (ha0 : 0 ≤ a)
    (hb1 : b ≤ 1) (hp : p ∈ Ioo a b) (hfix : f p = p) (hlam : 1 < lam)
    (hexp : ∀ ⦃u v : ℝ⦄, a ≤ u → u ≤ v → v ≤ b → lam * (v - u) ≤ |f u - f v|) :
    ¬ Dynamics.IsDiscreteLyapunovStableIn f (Icc 0 1) p := by
  intro hstab
  rw [Dynamics.isDiscreteLyapunovStableIn_iff_dist] at hstab
  set ε : ℝ := min (p - a) (b - p) with hε_def
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2)
  obtain ⟨δ, hδ, hstab_ball⟩ := hstab ε hε_pos
  set x : ℝ := p + min (δ / 2) (ε / 2) with hx_def
  have hmin_pos : 0 < min (δ / 2) (ε / 2) := lt_min (half_pos hδ) (half_pos hε_pos)
  have hx_lt_b : x ≤ b := by
    linarith [min_le_right (δ / 2) (ε / 2), min_le_right (p - a) (b - p)]
  have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans (hp.1.le.trans (by linarith)), hx_lt_b.trans hb1⟩
  have hdist : dist x p < δ := by
    rw [Real.dist_eq, show x - p = min (δ / 2) (ε / 2) by linarith, abs_of_pos hmin_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hmem : ∀ n : ℕ, f^[n] x ∈ Icc a b := fun n ↦ by
    have hb := hstab_ball x hx01 hdist n; rw [Real.dist_eq, abs_lt] at hb
    exact ⟨by linarith [hb.1, min_le_left (p - a) (b - p)],
      by linarith [hb.2, min_le_right (p - a) (b - p)]⟩
  have hgrow : ∀ n : ℕ, lam ^ n * |x - p| ≤ |f^[n] x - p| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hyn := hmem n
      have hstep : lam * |f^[n] x - p| ≤ |f (f^[n] x) - p| := by
        rcases le_total (f^[n] x) p with hle | hle
        · have h := hexp hyn.1 hle hp.2.le
          rw [hfix, abs_sub_comm] at h
          rwa [abs_of_nonpos (sub_nonpos.mpr hle), abs_sub_comm, neg_sub]
        · have h := hexp hp.1.le hle hyn.2
          rw [hfix, abs_sub_comm] at h; rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans hstep
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ε / |x - p|) hlam
  have hxne : 0 < |x - p| := abs_pos.mpr (by linarith)
  have hlt : ε < lam ^ n * |x - p| := by
    have := mul_lt_mul_of_pos_right hn hxne; rwa [div_mul_cancel₀ _ hxne.ne'] at this
  have hb := hstab_ball x hx01 hdist n; rw [Real.dist_eq] at hb; linarith [hgrow n]

/-- No point $p \in [0, 1]$ is locally Lyapunov stable in $[0, 1]$ under
`mapXor cubicMap invertedTentMap`. -/
theorem not_exists_stable_fixedPt_mapXor_cubicMap_invertedTentMap :
    ∀ p ∈ Icc (0 : ℝ) 1,
      ¬ Dynamics.IsDiscreteLyapunovStableIn
          (mapXor cubicMap invertedTentMap) (Icc 0 1) p := by
  intro p hp hstab
  have hfix : mapXor cubicMap invertedTentMap p = p := hstab.isFixedPt hp
  rcases lt_or_ge (1 / 2) p with hp_gt | hp_le
  · exact absurd hfix (cubicInvTent_lt_of_half_lt hp_gt hp.2).ne
  · rcases lt_or_ge (1 / 4) p with hp_q | hp_q
    · rcases eq_or_lt_of_le hp_le with rfl | hp_lt
      · rw [Dynamics.isDiscreteLyapunovStableIn_iff_dist] at hstab
        obtain ⟨δ, hδ, hstab_ball⟩ := hstab (1 / 10) (by norm_num)
        set x : ℝ := 1 / 2 + min (δ / 2) (1 / 20) with hx_def
        have hmin_pos : 0 < min (δ / 2) (1 / 20) := lt_min (half_pos hδ) (by norm_num)
        have hx01 : x ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith, by linarith [min_le_right (δ / 2) (1 / 20 : ℝ)]⟩
        have hdist : dist x (1 / 2) < δ := by
          rw [Real.dist_eq, show x - 1 / 2 = min (δ / 2) (1 / 20) by linarith,
            abs_of_pos hmin_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ)
        have hbound : ∀ n : ℕ,
            |(mapXor cubicMap invertedTentMap)^[n] x - 1 / 2| < 1 / 10 := fun n ↦ by
          simpa only [Real.dist_eq] using hstab_ball x hx01 hdist n
        have hgrow : ∀ m : ℕ, ∃ n : ℕ,
            (2 : ℝ) ^ m * |x - 1 / 2| ≤ |(mapXor cubicMap invertedTentMap)^[n] x - 1 / 2| := by
          intro m
          induction m with
          | zero => exact ⟨0, by simp⟩
          | succ m ih =>
            obtain ⟨n, hn⟩ := ih
            set y := (mapXor cubicMap invertedTentMap)^[n] x with hy_def
            have hy_pos : 0 < |y - 1 / 2| :=
              lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) m) (abs_pos.mpr (by linarith))) hn
            have hy_lt : |y - 1 / 2| < 1 / 10 := hbound n
            rcases lt_trichotomy y (1 / 2) with hy_l | hy_eq | hy_r
            · have hs0 : 0 < 1 / 2 - y := by linarith
              have hs1 : 1 / 2 - y < 1 / 10 := by
                rw [abs_of_neg (by linarith)] at hy_lt; linarith
              have hcsy := cubicInvTent_eq_of_mem_eighth_half (by linarith) hy_l.le
              set t := mapXor cubicMap invertedTentMap y - 1 / 2 with ht_def
              have ht_lo : (21 / 25 : ℝ) * (1 / 2 - y) ≤ t := by
                have hsq : (1 / 2 - y) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith
                rw [ht_def, hcsy]; nlinarith
              have ht_hi : t < 1 / 10 := by
                have hb1 := hbound (n + 1); rw [Function.iterate_succ_apply'] at hb1
                exact (abs_lt.mp hb1).2
              have hstep2 := (cubicInvTent_half_add_small
                ((mul_nonneg (by norm_num) hs0.le).trans ht_lo) ht_hi.le).2
              rw [show (1 / 2 : ℝ) + t = mapXor cubicMap invertedTentMap y by linarith] at hstep2
              refine ⟨n + 2, ?_⟩
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hy_def]
              have hle_abs :
                  (84 / 25 : ℝ) * |y - 1 / 2| ≤
                    |mapXor cubicMap invertedTentMap
                      (mapXor cubicMap invertedTentMap y) - 1 / 2| := by
                rw [abs_of_neg (by linarith)]
                linarith [neg_le_abs
                  (mapXor cubicMap invertedTentMap (mapXor cubicMap invertedTentMap y) - 1 / 2)]
              rw [pow_succ', mul_assoc]
              exact (mul_le_mul_of_nonneg_left hn (by norm_num)).trans
                ((by linarith [abs_nonneg (y - 1 / 2)] :
                  2 * |y - 1 / 2| ≤ (84 / 25) * |y - 1 / 2|).trans hle_abs)
            · exact (hy_pos.ne' (by simp [hy_eq])).elim
            · have ht0 : 0 < y - 1 / 2 := by linarith
              have ht1 : y - 1 / 2 < 1 / 10 := by rw [abs_of_pos ht0] at hy_lt; linarith
              have hstep1 := (cubicInvTent_half_add_small ht0.le ht1.le).2
              rw [show (1 / 2 : ℝ) + (y - 1 / 2) = y by ring] at hstep1
              refine ⟨n + 1, ?_⟩
              rw [Function.iterate_succ_apply', ← hy_def]
              have hle_abs : 4 * |y - 1 / 2| ≤ |mapXor cubicMap invertedTentMap y - 1 / 2| := by
                rw [abs_of_pos ht0]
                linarith [neg_le_abs (mapXor cubicMap invertedTentMap y - 1 / 2)]
              rw [pow_succ', mul_assoc]
              exact (mul_le_mul_of_nonneg_left hn (by norm_num)).trans
                ((by linarith [abs_nonneg (y - 1 / 2)] :
                  2 * |y - 1 / 2| ≤ 4 * |y - 1 / 2|).trans hle_abs)
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((1 / 10 : ℝ) / |x - 1 / 2|)
          (by norm_num : (1 : ℝ) < 2)
        have hxne : 0 < |x - 1 / 2| := abs_pos.mpr (by linarith)
        obtain ⟨n, hn⟩ := hgrow m
        have hlt : 1 / 10 < (2 : ℝ) ^ m * |x - 1 / 2| := by
          have := mul_lt_mul_of_pos_right hm hxne; rwa [div_mul_cancel₀ _ hxne.ne'] at this
        linarith [hbound n]
      · exact absurd hfix (hp_lt.trans (cubicInvTent_gt_half_of_quarter_half hp_q hp_lt)).ne'
    · rcases le_total p (1 / 9) with hp9 | hp9
      · have hp_pos : 0 < p := lt_of_le_of_ne hp.1 fun h ↦ by
          rw [← h, cubicInvTent_zero] at hfix; norm_num at hfix
        have hp_lt9 : p < 1 / 9 := lt_of_le_of_ne hp9 fun h ↦ by
          rw [h, cubicInvTent_one_ninth] at hfix; norm_num at hfix
        exact not_lyapunovStableIn_of_expand_Ioo (lam := 5) le_rfl (by norm_num)
          ⟨hp_pos, hp_lt9⟩ hfix (by norm_num)
          (fun _ _ hu0 huv hv9 ↦ cubicInvTent_expand_left_ninth hu0 huv hv9) hstab
      · rcases le_total p (1 / 8) with hp8 | hp8
        · linarith [cubicInvTent_le_of_mem_ninth_eighth hp9 hp8]
        · have hp_gt8 : 1 / 8 < p := lt_of_le_of_ne hp8 fun h ↦ by
            rw [← h, cubicInvTent_one_eighth] at hfix; norm_num at hfix
          have hp_lt4 : p < 1 / 4 := lt_of_le_of_ne hp_q fun h ↦ by
            rw [h, cubicInvTent_quarter] at hfix; norm_num at hfix
          refine not_lyapunovStableIn_of_expand_Ioo (lam := 2) (by norm_num) (by norm_num)
            ⟨hp_gt8, hp_lt4⟩ hfix (by norm_num) ?_ hstab
          intro u v hu8 huv hv4
          exact (cubicInvTent_expand_eighth_quarter hu8 huv hv4).trans (le_abs_self _) |>.trans_eq
            (abs_sub_comm _ _)

end CubicXorInvertedTentErratum

end Papers.arxiv_2101_00053
