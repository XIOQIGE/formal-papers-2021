module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreenivas Gollapudi, Guru Guruganesh,
   Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider, "Contextual
   Recommendations and Low-Regret Cutting-Plane Algorithms", arXiv:2106.04819 (v1),
   https://arxiv.org/abs/2106.04819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ApproximateGrunbaum
public import PaperLib.Geometry.Convex.CurvatureCentroid
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.OrthogonalGroup
public import Papers.arxiv_2106_04819.CuttingPlaneGeometry
public import Papers.arxiv_2106_04819.JohnEllipsoidRegret

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Near-Centroid Contraction and `O(d log T)` Cutting-Plane Regret

This module formalizes the near-centroid Minkowski ball contraction lemma (`lem:volume-reduction`,
`cutting_planes.tex:93-109`), its compact-convex extension, the `O(d log T)` cutting-plane
algorithm querying `Convex.centroid (K_t + (T⁻¹ : ℝ) • unitBall d)` (`thm:dlogt`,
`cutting_planes.tex:113-130`), and its contextual-recommendation instantiation (`intro.tex:18, 87`).

## Main declarations

- `Papers.arxiv_2106_04819.near_centroid_volume_reduction`: `9 / 10` volume contraction for a
  near-centroid halfspace intersection expanded by `r • unitBall d`.
- `Papers.arxiv_2106_04819.volumeReal_inter_halfspace_add_closedBall_le_of_compact_convex`:
  compact-convex extension of `near_centroid_volume_reduction` for `0 < r` and `b = 0` or strict
  `|b| < width K u / (16 * Real.exp 1 * d)`.
- `Papers.arxiv_2106_04819.shifted_centroid_cutting_plane_regret`: `O(d log T)` regret bound
  for the cutting-plane algorithm querying `Convex.centroid (K_t + (T⁻¹ : ℝ) • unitBall d)`.
- `Papers.arxiv_2106_04819.shiftedCentroidRule`,
  `Papers.arxiv_2106_04819.shiftedCentroidRule_mem_unitBall_of_valid`,
  `Papers.arxiv_2106_04819.shifted_centroid_rule_cutting_plane_regret`, and
  `Papers.arxiv_2106_04819.contextual_rec_shifted_centroid_regret`: history-based cutting-plane
  rule and contextual recommendation `O(d log T)` regret bound (`intro.tex:18, 87`).

## Source correspondence

- `cutting_planes.tex`:
  - `lem:volume-reduction` (`cutting_planes.tex:93-109`): `near_centroid_volume_reduction`.
  - `thm:dlogt` (`cutting_planes.tex:113-130`): `shifted_centroid_cutting_plane_regret`,
    `shiftedCentroidRule`, `shifted_centroid_rule_cutting_plane_regret`.
- `intro.tex:18, 87`:
  `contextual_rec_shifted_centroid_regret`.

## Formalization Notes

None (a proof-text direction typo `≥` in `cutting_planes.tex:107` does not affect the theorem
statement).
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace Topology

/-! ### 1. Near-centroid contraction (`lem:volume-reduction`) -/

section Contraction

/-- Near-centroid Minkowski ball volume reduction (`lem:volume-reduction`,
`cutting_planes.tex:93-109`): for a full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin d)`
(`1 ≤ d`), unit direction `u ∈ unitSphere d`, offset `b : ℝ`, radius `0 ≤ r`, and
`c = Convex.centroid (K + r • unitBall d)`, if both `r` and `|b|` are at most
`Convex.width K u / (16 * Real.exp 1 * d)`, then
`volume.real ((K ∩ {x | -b ≤ ⟪u, x - c⟫_ℝ}) + r • unitBall d)` is at most
`(9 / 10 : ℝ) * volume.real (K + r • unitBall d)`. -/
theorem near_centroid_volume_reduction {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex.IsConvexBody K)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitSphere d) (b : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hr_le : r ≤ Convex.width K u / (16 * Real.exp 1 * (d : ℝ)))
    (hb_le : |b| ≤ Convex.width K u / (16 * Real.exp 1 * (d : ℝ))) :
    let c : EuclideanSpace ℝ (Fin d) := Convex.centroid (K + r • unitBall d)
    volume.real ((K ∩ {x | -b ≤ ⟪u, x - c⟫_ℝ}) + r • unitBall d) ≤
      (9 / 10 : ℝ) * volume.real (K + r • unitBall d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  simpa only [unitBall_def] using
    Convex.volumeReal_inter_halfspace_add_closedBall_le hK (mem_unitSphere_iff.mp hu) b hr
      (by simpa only [finrank_euclideanSpace_fin] using hr_le)
      (by simpa only [finrank_euclideanSpace_fin] using hb_le)

/-- Compact-convex extension of `near_centroid_volume_reduction` for `0 < r` and any `b`
satisfying `b = 0 ∨ |b| < Convex.width K u / (16 * Real.exp 1 * d)`. -/
theorem volumeReal_inter_halfspace_add_closedBall_le_of_compact_convex
    {d : ℕ} (hd : 1 ≤ d) {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : Convex ℝ K) (hKcp : IsCompact K) (hKne : K.Nonempty)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (b : ℝ) {r : ℝ} (hr : 0 < r)
    (hr_le : r ≤ Convex.width K u / (16 * Real.exp 1 * (d : ℝ)))
    (hb_lt : b = 0 ∨ |b| < Convex.width K u / (16 * Real.exp 1 * (d : ℝ))) :
    let c : EuclideanSpace ℝ (Fin d) := Convex.centroid (K + r • Metric.closedBall 0 1)
    volume.real ((K ∩ {x | -b ≤ ⟪u, x - c⟫_ℝ}) + r • Metric.closedBall 0 1) ≤
      (9 / 10 : ℝ) * volume.real (K + r • Metric.closedBall 0 1) := by
  intro c; have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  let L : Set (EuclideanSpace ℝ (Fin d)) := K + r • B
  have hL_body : Convex.IsConvexBody L := by
    have h := ((Convex.isConvexBody_closedBall (0 : EuclideanSpace ℝ (Fin d)) one_pos).smul
      hr.ne').add_of_convex_isCompact_nonempty hKc hKcp hKne
    rwa [add_comm] at h
  have hL_vol_pos : 0 < volume.real L := hL_body.volumeReal_pos
  have hwK_pos : 0 < Convex.width K u := by
    have hpos : 0 < r * (16 * Real.exp 1 * (d : ℝ)) := by positivity
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Real.exp 1 * (d : ℝ))).mp hr_le
    linarith
  let eps : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ by dsimp [eps]; positivity
  have heps_anti : Antitone eps := fun a b hab ↦
    inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have heps_tendsto : Filter.Tendsto eps Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let K_eps : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ K + eps k • B
  let L_eps : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ L + eps k • B
  have hK_eps_body : ∀ k : ℕ, Convex.IsConvexBody (K_eps k) := fun k ↦ by
    have h := ((Convex.isConvexBody_closedBall (0 : EuclideanSpace ℝ (Fin d)) one_pos).smul
      (heps_pos k).ne').add_of_convex_isCompact_nonempty hKc hKcp hKne
    rwa [add_comm] at h
  have hL_eps_eq : ∀ k : ℕ, K_eps k + r • B = L_eps k := fun k ↦ by
    dsimp only [K_eps, L_eps, L]; rw [add_right_comm]
  have hL_eps_comp : ∀ k : ℕ, IsCompact (L_eps k) := fun k ↦
    hL_body.isCompact.add ((isCompact_closedBall 0 1).smul (eps k))
  have hL_sub_eps : ∀ k : ℕ, L ⊆ L_eps k := fun k x hx ↦
    ⟨x, hx, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩, by simp⟩
  have hL_eps_anti : Antitone L_eps := by
    intro a b hab _ ⟨x, hxL, y, hy, hsum⟩
    obtain ⟨z, hz, hzy⟩ := hy
    have hzb : (eps b / eps a) • z ∈ B := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg (heps_pos b).le (heps_pos a).le)]
      have hdiv : eps b / eps a ≤ 1 := (div_le_one (heps_pos a)).mpr (heps_anti hab)
      have hz1 : ‖z‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
      exact (mul_le_mul hdiv hz1 (norm_nonneg z) zero_le_one).trans_eq (mul_one 1)
    refine ⟨x, hxL, eps a • ((eps b / eps a) • z), ⟨(eps b / eps a) • z, hzb, rfl⟩, ?_⟩
    dsimp only at hzy hsum ⊢; rw [smul_smul, mul_div_cancel₀ _ (heps_pos a).ne', hzy, hsum]
  have hL_iInter : (⋂ k : ℕ, L_eps k) = L := by
    refine Subset.antisymm (fun y hy ↦ ?_) (subset_iInter hL_sub_eps)
    rw [mem_iInter] at hy; choose x hxL _ hball hxy using fun k ↦ hy k
    have hx_tendsto : Filter.Tendsto x Filter.atTop (nhds y) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) heps_tendsto
      obtain ⟨z, hz, hzk⟩ := hball k; have h1 := hxy k; dsimp only at hzk h1
      have hdiff : x k - y = -(eps k • z) := by rw [← h1, ← hzk]; abel
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (heps_pos k).le]
      have hz1 : ‖z‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
      have heps_nn : 0 ≤ eps k := (heps_pos k).le; nlinarith
    exact hL_body.isClosed.mem_of_tendsto hx_tendsto (Filter.Eventually.of_forall hxL)
  have hvol_tendsto : Filter.Tendsto (fun k ↦ volume.real (L_eps k)) Filter.atTop
      (nhds (volume.real L)) := by
    have hmeas_tendsto := tendsto_measure_iInter_atTop
      (fun k ↦ (hL_eps_comp k).isClosed.measurableSet.nullMeasurableSet) hL_eps_anti
      ⟨0, ((hL_eps_comp 0).measure_lt_top (μ := volume)).ne⟩
    rw [hL_iInter] at hmeas_tendsto
    exact (ENNReal.tendsto_toReal hL_body.volume_ne_top).comp hmeas_tendsto
  have hint_tendsto : Filter.Tendsto (fun k ↦ ∫ x in L_eps k, x) Filter.atTop
      (nhds (∫ x in L, x)) := by
    simp_rw [← integral_indicator ((hL_eps_comp _).isClosed.measurableSet),
      ← integral_indicator hL_body.isClosed.measurableSet]
    refine tendsto_integral_of_dominated_convergence
      (bound := (L_eps 0).indicator (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖))
      (fun k ↦ continuous_id.aestronglyMeasurable.indicator (hL_eps_comp k).isClosed.measurableSet)
      ((continuous_norm.continuousOn.integrableOn_compact (hL_eps_comp 0)).integrable_indicator
        (hL_eps_comp 0).isClosed.measurableSet)
      (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
    · by_cases hxk : x ∈ L_eps k
      · simp [hxk, hL_eps_anti (Nat.zero_le k) hxk]
      · simp only [indicator_of_notMem hxk, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) x
    · by_cases hxL : x ∈ L
      · simp [hxL, fun k ↦ hL_sub_eps k hxL]
      · have hnot : x ∉ ⋂ k : ℕ, L_eps k := hL_iInter.symm ▸ hxL
        rw [mem_iInter] at hnot; push Not at hnot; obtain ⟨k₀, hk₀⟩ := hnot
        exact tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨k₀, fun k hk ↦ by
          rw [indicator_of_notMem (fun hmem ↦ hk₀ (hL_eps_anti hk hmem)), indicator_of_notMem hxL]⟩)
  have hc_tendsto : Filter.Tendsto (fun k ↦ Convex.centroid (L_eps k)) Filter.atTop (nhds c) := by
    simp only [Convex.centroid_def, c]; exact (hvol_tendsto.inv₀ hL_vol_pos.ne').smul hint_tendsto
  let W : ℝ := Convex.width K u / (16 * Real.exp 1 * (d : ℝ))
  have hW_pos : 0 < W := by dsimp [W]; positivity
  let δ : ℝ := W - |b|
  have hδ_pos : 0 < δ := by
    rcases hb_lt with rfl | hb_lt'
    · simpa [δ] using hW_pos
    · exact sub_pos.mpr hb_lt'
  have hev_close : ∀ᶠ k in Filter.atTop, ‖Convex.centroid (L_eps k) - c‖ ≤ δ :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hc_tendsto).eventually (ge_mem_nhds hδ_pos)
  have hev_bound : ∀ᶠ k in Filter.atTop,
      volume.real ((K ∩ {x | -b ≤ ⟪u, x - c⟫_ℝ}) + r • B) ≤
        (9 / 10 : ℝ) * volume.real (L_eps k) := by
    refine hev_close.mono fun k hk ↦ ?_
    let c_k := Convex.centroid (K_eps k + r • B)
    have hck_eq : c_k = Convex.centroid (L_eps k) := by dsimp only [c_k]; rw [hL_eps_eq k]
    let b_k : ℝ := b + ⟪u, c_k - c⟫_ℝ
    have hw_le_wk : Convex.width K u ≤ Convex.width (K_eps k) u :=
      Convex.width_le_width_add_closedBall hKc hKcp hKne (heps_pos k).le u
    have hbk_le : |b_k| ≤ Convex.width (K_eps k) u / (16 * Real.exp 1 * (d : ℝ)) := by
      calc |b_k| ≤ |b| + |⟪u, c_k - c⟫_ℝ| := abs_add_le b _
        _ ≤ |b| + ‖u‖ * ‖c_k - c‖ := add_le_add le_rfl (abs_real_inner_le_norm _ _)
        _ = |b| + ‖Convex.centroid (L_eps k) - c‖ := by rw [hu, one_mul, hck_eq]
        _ ≤ |b| + δ := add_le_add le_rfl hk
        _ = W := by dsimp [δ]; ring
        _ ≤ Convex.width (K_eps k) u / (16 * Real.exp 1 * (d : ℝ)) :=
            div_le_div_of_nonneg_right hw_le_wk (by positivity)
    have hr_le_k : r ≤ Convex.width (K_eps k) u / (16 * Real.exp 1 * (d : ℝ)) :=
      hr_le.trans (div_le_div_of_nonneg_right hw_le_wk (by positivity))
    have hsub : (K ∩ {x | -b ≤ ⟪u, x - c⟫_ℝ}) + r • B ⊆
        (K_eps k ∩ {x | -b_k ≤ ⟪u, x - c_k⟫_ℝ}) + r • B := by
      refine add_subset_add_right ?_; rintro x ⟨hxK, hxu⟩; change -b ≤ ⟪u, x - c⟫_ℝ at hxu
      refine ⟨⟨x, hxK, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩, by simp⟩, ?_⟩
      change -(b + ⟪u, c_k - c⟫_ℝ) ≤ ⟪u, x - c_k⟫_ℝ
      have heq : ⟪u, x - c_k⟫_ℝ + ⟪u, c_k - c⟫_ℝ = ⟪u, x - c⟫_ℝ := by
        rw [← inner_add_right, sub_add_sub_cancel]
      linarith
    have hvol_mono : volume.real ((K ∩ {x | -b ≤ ⟪u, x - c⟫_ℝ}) + r • B) ≤
        volume.real ((K_eps k ∩ {x | -b_k ≤ ⟪u, x - c_k⟫_ℝ}) + r • B) :=
      ENNReal.toReal_mono
        ((((hK_eps_body k).isCompact.inter_right (isClosed_le continuous_const
          (continuous_const.inner (continuous_id.sub continuous_const)))).add
          ((isCompact_closedBall 0 1).smul r)).measure_lt_top (μ := volume)).ne (measure_mono hsub)
    have hstep_k := Convex.volumeReal_inter_halfspace_add_closedBall_le (hK_eps_body k) hu b_k hr.le
      (by simpa only [finrank_euclideanSpace_fin] using hr_le_k)
      (by simpa only [finrank_euclideanSpace_fin] using hbk_le)
    dsimp only at hstep_k; rw [hL_eps_eq k, ← hck_eq] at hstep_k; exact hvol_mono.trans hstep_k
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul hvol_tendsto) hev_bound

end Contraction

/-! ### 2. `O(d log T)` shifted-centroid cutting-plane algorithm (`thm:dlogt`) -/

section DLogT

/-- `O(d log T)` cutting-plane regret bound (`thm:dlogt`, `cutting_planes.tex:113-130`):
for any dimension `1 ≤ d`, horizon `1 ≤ T`, and hidden point `wStar ∈ unitBall d`, if at every
round `t` the learner queries
`p t = Convex.centroid (knowledgeSetSeq p v t + ((T : ℝ)⁻¹) • unitBall d)` and the separation
oracle returns `v t ∈ unitSphere d` with `0 ≤ ⟪wStar - p t, v t⟫_ℝ`, then
`cuttingPlaneRegret wStar p v T` is at most
`51 * (d : ℝ) + (40 / Real.log (10 / 9)) * ((d : ℝ) * Real.log (2 * (T : ℝ)) + 1)`. -/
theorem shifted_centroid_cutting_plane_regret {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {p v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ t, p t = Convex.centroid (knowledgeSetSeq p v t + ((T : ℝ)⁻¹) • unitBall d))
    (hv : ∀ t, v t ∈ unitSphere d ∧ 0 ≤ ⟪wStar - p t, v t⟫_ℝ) :
    cuttingPlaneRegret wStar p v T ≤
      51 * (d : ℝ) +
        (40 / Real.log (10 / 9)) * ((d : ℝ) * Real.log (2 * (T : ℝ)) + 1) := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  let r : ℝ := (T : ℝ)⁻¹; have hr_pos : 0 < r := inv_pos.mpr hT_pos
  have hr_le_one : r ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hT)
  have hwStar_mem : ∀ t, wStar ∈ knowledgeSetSeq p v t := fun t ↦
    mem_knowledgeSetSeq hwStar fun s _ ↦ (hv s).2
  let K_r : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun t ↦ knowledgeSetSeq p v t + r • unitBall d
  have hKr_body : ∀ t, Convex.IsConvexBody (K_r t) := fun t ↦ by
    have h := ((isConvexBody_unitBall d).smul hr_pos.ne').add_of_convex_isCompact_nonempty
      (knowledgeSetSeq_convex p v t) (knowledgeSetSeq_compact p v t) ⟨wStar, hwStar_mem t⟩
    rwa [add_comm] at h
  have hpt_mem : ∀ t, p t ∈ K_r t := fun t ↦ by
    rw [hp t]; exact interior_subset (Convex.centroid_mem_interior (hKr_body t).convex
      (hKr_body t).isCompact (hKr_body t).nonempty_interior)
  let Φ : ℕ → ℝ := fun t ↦ volume.real (K_r t)
  have hΦ_mono : ∀ t, Φ (t + 1) ≤ Φ t := fun t ↦ ENNReal.toReal_mono (hKr_body t).volume_ne_top
    (measure_mono (add_subset_add_right (knowledgeSetSeq_antitone p v (Nat.le_succ t))))
  let thresh : ℝ := 50 * (d : ℝ) / (T : ℝ)
  let S_large : Finset ℕ := (Finset.range T).filter
    (fun t ↦ thresh ≤ Convex.width (knowledgeSetSeq p v t) (v t))
  let S_small : Finset ℕ := (Finset.range T).filter
    (fun t ↦ ¬ thresh ≤ Convex.width (knowledgeSetSeq p v t) (v t))
  have hsplit_sum : cuttingPlaneRegret wStar p v T =
      (∑ t ∈ S_small, ⟪wStar - p t, v t⟫_ℝ) + ∑ t ∈ S_large, ⟪wStar - p t, v t⟫_ℝ := by
    rw [cuttingPlaneRegret_def, add_comm]; exact (Finset.sum_filter_add_sum_filter_not
      (Finset.range T) (fun t ↦ thresh ≤ Convex.width (knowledgeSetSeq p v t) (v t)) _).symm
  have hsmall_each : ∀ t ∈ S_small, ⟪wStar - p t, v t⟫_ℝ ≤ 51 * (d : ℝ) / (T : ℝ) := by
    intro t ht; simp only [S_small, Finset.mem_filter, Finset.mem_range, not_le] at ht
    obtain ⟨x_t, hx_t, _, ⟨z_t, hz_t, rfl⟩, hp_eq⟩ := hpt_mem t
    have hvt : ‖v t‖ = 1 := mem_unitSphere_iff.mp (hv t).1
    have hzt : ‖z_t‖ ≤ 1 := mem_unitBall_iff.mp hz_t
    have hw_diff : ⟪wStar - x_t, v t⟫_ℝ ≤ Convex.width (knowledgeSetSeq p v t) (v t) := by
      rw [inner_sub_left, real_inner_comm (v t) wStar, real_inner_comm (v t) x_t]
      exact Convex.inner_sub_inner_le_width (knowledgeSetSeq_compact p v t).isBounded
        (hwStar_mem t) hx_t (v t)
    have hrz_bound : -⟪r • z_t, v t⟫_ℝ ≤ r := by
      have habs : |⟪r • z_t, v t⟫_ℝ| ≤ r := by
        rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg hr_pos.le]
        have h1 : r * |⟪z_t, v t⟫_ℝ| ≤ r * (‖z_t‖ * ‖v t‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr_pos.le
        rw [hvt, mul_one] at h1; nlinarith
      linarith [neg_abs_le ⟪r • z_t, v t⟫_ℝ]
    have hinner_split : ⟪wStar - p t, v t⟫_ℝ = ⟪wStar - x_t, v t⟫_ℝ - ⟪r • z_t, v t⟫_ℝ := by
      rw [← hp_eq, show wStar - (x_t + r • z_t) = (wStar - x_t) - r • z_t by abel, inner_sub_left]
    have hr_le_d : r ≤ (d : ℝ) / (T : ℝ) := by
      dsimp [r]; rw [← one_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hd) hT_pos.le
    dsimp [thresh] at ht
    linarith [show 50 * (d : ℝ) / (T : ℝ) + (d : ℝ) / (T : ℝ) = 51 * (d : ℝ) / (T : ℝ) by ring]
  have hsmall_sum : ∑ t ∈ S_small, ⟪wStar - p t, v t⟫_ℝ ≤ 51 * (d : ℝ) := by
    have h1 : ∑ t ∈ S_small, ⟪wStar - p t, v t⟫_ℝ ≤ (S_small.card : ℝ) * (51 * (d : ℝ) / (T : ℝ)) :=
      (Finset.sum_le_sum hsmall_each).trans_eq (by simp)
    have h2 : (S_small.card : ℝ) * (51 * (d : ℝ) / (T : ℝ)) ≤ (T : ℝ) * (51 * (d : ℝ) / (T : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) (by positivity)
    rw [mul_div_cancel₀ _ hT_pos.ne'] at h2; linarith
  have hlarge_contract : ∀ t ∈ S_large, Φ (t + 1) ≤ (9 / 10 : ℝ) * Φ t := by
    intro t ht; simp only [S_large, Finset.mem_filter, Finset.mem_range] at ht
    have hr_le_w :
        r ≤ Convex.width (knowledgeSetSeq p v t) (v t) / (16 * Real.exp 1 * (d : ℝ)) := by
      have he3 : Real.exp 1 ≤ 3125 / 1024 := by
        have h5 : (4 / 5 : ℝ) ^ 5 ≤ (Real.exp (-1 / 5 : ℝ)) ^ 5 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]) 5
        rw [← Real.exp_nat_mul, show (5 : ℕ) * (-1 / 5 : ℝ) = -(1 : ℝ) by norm_num,
          Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)] at h5; linarith
      have hden_le : 16 * Real.exp 1 * (d : ℝ) ≤ 50 * (d : ℝ) := by nlinarith
      have h1 : r ≤ thresh / (50 * (d : ℝ)) := by
        dsimp [r, thresh]; field_simp [hT_pos.ne', hd_pos.ne']; norm_num
      have hw_nn : 0 ≤ Convex.width (knowledgeSetSeq p v t) (v t) := by
        have h3 := ht.2; dsimp [thresh] at h3
        linarith [show (0 : ℝ) ≤ 50 * (d : ℝ) / (T : ℝ) by positivity]
      calc r ≤ thresh / (50 * (d : ℝ)) := h1
        _ ≤ Convex.width (knowledgeSetSeq p v t) (v t) / (50 * (d : ℝ)) :=
            div_le_div_of_nonneg_right ht.2 (by positivity)
        _ ≤ Convex.width (knowledgeSetSeq p v t) (v t) / (16 * Real.exp 1 * (d : ℝ)) :=
            div_le_div_of_nonneg_left hw_nn (by positivity) hden_le
    have hred := volumeReal_inter_halfspace_add_closedBall_le_of_compact_convex hd
      (knowledgeSetSeq_convex p v t) (knowledgeSetSeq_compact p v t) ⟨wStar, hwStar_mem t⟩
      (mem_unitSphere_iff.mp (hv t).1) 0 hr_pos hr_le_w (Or.inl rfl)
    dsimp only at hred; rw [neg_zero, ← unitBall_def, ← hp t] at hred
    have hK_next_eq : knowledgeSetSeq p v (t + 1) =
        knowledgeSetSeq p v t ∩ {x | 0 ≤ ⟪v t, x - p t⟫_ℝ} := by
      ext x; simp only [knowledgeSetSeq_succ, mem_inter_iff, mem_halfspaceCut_iff, mem_ofPred_eq,
        real_inner_comm (v t)]
    change volume.real (knowledgeSetSeq p v (t + 1) + r • unitBall d) ≤ (9 / 10 : ℝ) * Φ t
    rwa [hK_next_eq]
  have hΦ_iter : ∀ k ≤ T, Φ k ≤ (9 / 10 : ℝ) ^ ((S_large.filter (· < k)).card) * Φ 0 := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hfilter : S_large.filter (· < k + 1) =
          if k ∈ S_large then insert k (S_large.filter (· < k)) else S_large.filter (· < k) := by
        ext x; simp only [Finset.mem_filter, Nat.lt_succ_iff_lt_or_eq]
        split_ifs with hkS <;> simp only [Finset.mem_insert, Finset.mem_filter]
        · exact ⟨fun h ↦ by
              rcases h with ⟨hxS, hxk | rfl⟩; exacts [Or.inr ⟨hxS, hxk⟩, Or.inl rfl],
            fun h ↦ by
              rcases h with rfl | ⟨hxS, hxt⟩; exacts [⟨hkS, Or.inr rfl⟩, ⟨hxS, Or.inl hxt⟩]⟩
        · exact ⟨fun ⟨hxS, h⟩ ↦ ⟨hxS, h.resolve_right fun hxk ↦ hkS (hxk ▸ hxS)⟩,
            fun ⟨hxS, hxt⟩ ↦ ⟨hxS, Or.inl hxt⟩⟩
      split_ifs at hfilter with hkS
      · rw [hfilter, Finset.card_insert_of_notMem (by simp), pow_succ']
        have hstep_mul := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num : (0 : ℝ) ≤ 9 / 10)
        linarith [hlarge_contract k hkS, show (9 / 10 : ℝ) *
          ((9 / 10 : ℝ) ^ (S_large.filter (· < k)).card * Φ 0) =
          (9 / 10 : ℝ) * (9 / 10 : ℝ) ^ (S_large.filter (· < k)).card * Φ 0 by ring]
      · rw [hfilter]; exact (hΦ_mono k).trans (ih (by omega))
  have hΦ_m := hΦ_iter T le_rfl
  have hfilter_m : S_large.filter (· < T) = S_large := by
    ext t; simp only [S_large, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
  rw [hfilter_m] at hΦ_m
  have hvol_B1_pos : 0 < volume.real (unitBall d) := (isConvexBody_unitBall d).volumeReal_pos
  have hΦ_low : r ^ d * volume.real (unitBall d) ≤ Φ T := by
    have hsub : wStar +ᵥ (r • unitBall d) ⊆ K_r T := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨wStar, hwStar_mem T, z, hz, by simp⟩
    have hle := ENNReal.toReal_mono (hKr_body T).volume_ne_top (measure_mono hsub)
    rw [← measureReal_def, ← measureReal_def, measureReal_def, measure_vadd, ← measureReal_def,
      Convex.volumeReal_smul_nonneg hr_pos.le, finrank_euclideanSpace_fin] at hle; exact hle
  have hΦ_high : Φ 0 ≤ (2 : ℝ) ^ d * volume.real (unitBall d) := by
    have hsub : K_r 0 ⊆ (2 : ℝ) • unitBall d := by
      rw [smul_unitBall_eq_closedBall (by norm_num : (0 : ℝ) ≤ 2)]
      rintro _ ⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
      have hx1 : ‖x‖ ≤ 1 := mem_unitBall_iff.mp (knowledgeSetSeq_subset_unitBall p v 0 hx)
      have hz1 : ‖z‖ ≤ 1 := mem_unitBall_iff.mp hz
      have hnorm : ‖x + r • z‖ ≤ ‖x‖ + r * ‖z‖ :=
        (norm_add_le x (r • z)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le])
      nlinarith
    have hcomp2 : IsCompact ((2 : ℝ) • unitBall d) := (isCompact_unitBall d).smul (2 : ℝ)
    have hle := ENNReal.toReal_mono (hcomp2.measure_lt_top (μ := volume)).ne (measure_mono hsub)
    rw [← measureReal_def, ← measureReal_def,
      Convex.volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      finrank_euclideanSpace_fin] at hle; exact hle
  have hpow_le : r ^ d ≤ (9 / 10 : ℝ) ^ S_large.card * (2 : ℝ) ^ d := by
    refine le_of_mul_le_mul_right ?_ hvol_B1_pos
    calc r ^ d * volume.real (unitBall d) ≤ Φ T := hΦ_low
      _ ≤ (9 / 10 : ℝ) ^ S_large.card * Φ 0 := hΦ_m
      _ ≤ (9 / 10 : ℝ) ^ S_large.card * ((2 : ℝ) ^ d * volume.real (unitBall d)) :=
          mul_le_mul_of_nonneg_left hΦ_high (pow_nonneg (by norm_num) _)
      _ = (9 / 10 : ℝ) ^ S_large.card * (2 : ℝ) ^ d * volume.real (unitBall d) := by ring
  have hcard_large : (S_large.card : ℝ) ≤
      ((d : ℝ) * Real.log (2 * (T : ℝ)) + 1) / Real.log (10 / 9) := by
    have h1 : 1 ≤ (9 / 10 : ℝ) ^ S_large.card * (2 * (T : ℝ)) ^ d := by
      have hmul := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hT_pos.le d)
      have hlhs : r ^ d * (T : ℝ) ^ d = 1 := by
        dsimp [r]; rw [← mul_pow, inv_mul_cancel₀ hT_pos.ne', one_pow]
      have hrhs : (9 / 10 : ℝ) ^ S_large.card * (2 : ℝ) ^ d * (T : ℝ) ^ d =
          (9 / 10 : ℝ) ^ S_large.card * (2 * (T : ℝ)) ^ d := by rw [mul_assoc, ← mul_pow]
      linarith
    have hlog := Real.log_le_log zero_lt_one h1
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      show (9 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 10 / 9))]; linarith
  have hlarge_each : ∀ t ∈ S_large, ⟪wStar - p t, v t⟫_ℝ ≤ 40 := by
    intro t _; obtain ⟨x_t, hx_t, _, ⟨z_t, hz_t, rfl⟩, hp_eq⟩ := hpt_mem t
    have hx1 : ‖x_t‖ ≤ 1 := mem_unitBall_iff.mp (knowledgeSetSeq_subset_unitBall p v t hx_t)
    have hz1 : ‖z_t‖ ≤ 1 := mem_unitBall_iff.mp hz_t
    have hw1 : ‖wStar‖ ≤ 1 := mem_unitBall_iff.mp hwStar
    have hpt_norm : ‖p t‖ ≤ 2 := by
      rw [← hp_eq]; have hnorm : ‖x_t + r • z_t‖ ≤ ‖x_t‖ + r * ‖z_t‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le])
      nlinarith
    calc ⟪wStar - p t, v t⟫_ℝ ≤ ‖wStar - p t‖ * ‖v t‖ := real_inner_le_norm _ _
      _ = ‖wStar - p t‖ := by rw [mem_unitSphere_iff.mp (hv t).1, mul_one]
      _ ≤ ‖wStar‖ + ‖p t‖ := norm_sub_le _ _
      _ ≤ 40 := by linarith
  have hlarge_sum : ∑ t ∈ S_large, ⟪wStar - p t, v t⟫_ℝ ≤
      (40 / Real.log (10 / 9)) * ((d : ℝ) * Real.log (2 * (T : ℝ)) + 1) := by
    have hsum40 : ∑ t ∈ S_large, ⟪wStar - p t, v t⟫_ℝ ≤ (S_large.card : ℝ) * 40 :=
      (Finset.sum_le_sum hlarge_each).trans_eq (by simp)
    have hmul := mul_le_mul_of_nonneg_right hcard_large (by norm_num : (0 : ℝ) ≤ 40)
    linarith [show (((d : ℝ) * Real.log (2 * (T : ℝ)) + 1) / Real.log (10 / 9)) * 40 =
      (40 / Real.log (10 / 9)) * ((d : ℝ) * Real.log (2 * (T : ℝ)) + 1) by ring]
  linarith

end DLogT

/-! ### 3. History-based shifted-centroid rule and contextual recommendation corollary -/

section HistoryShiftedRule

/-- Cutting-plane query rule returning `Convex.centroid (historyKnowledgeSet hist + (T⁻¹) • B)`. -/
noncomputable def shiftedCentroidRule (d T : ℕ)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  Convex.centroid (historyKnowledgeSet hist + ((T : ℝ)⁻¹) • unitBall d)

theorem shiftedCentroidRule_def (d T : ℕ)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    shiftedCentroidRule d T hist =
      Convex.centroid (historyKnowledgeSet hist + ((T : ℝ)⁻¹) • unitBall d) := by rfl

/-- Whenever `historyKnowledgeSet hist` contains `wStar ∈ unitBall d` and `1 ≤ T`,
`shiftedCentroidRule d T hist` lies in `unitBall d`. -/
theorem shiftedCentroidRule_mem_unitBall_of_valid {d T : ℕ} (hT : 1 ≤ T)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hcut : ∀ pair ∈ hist, 0 ≤ ⟪wStar - pair.1, pair.2⟫_ℝ) :
    shiftedCentroidRule d T hist ∈ unitBall d := by
  obtain ⟨hc, hcp, hw, hsub⟩ := historyKnowledgeSet_properties hwStar hcut
  have hcurv : shiftedCentroidRule d T hist =
      Convex.curvaturePath (historyKnowledgeSet hist) ((T : ℝ)⁻¹) := by
    rw [shiftedCentroidRule_def, Convex.curvaturePath_def, unitBall_def]
  rw [hcurv]
  exact hsub (Convex.curvaturePath_mem_of_pos hc hcp ⟨wStar, hw⟩
    (inv_pos.mpr (Nat.cast_pos.mpr (by omega))))

/-- Adaptive strong-oracle form of `thm:dlogt` (`cutting_planes.tex:113-130`): against any
valid adaptive strong separation oracle on `unitBall d`, `shiftedCentroidRule d T` queries inside
`unitBall d` and incurs regret at most
`51 * d + (40 / Real.log (10 / 9)) * (d * Real.log (2 * T) + 1)` on every prefix `T' ≤ T`. -/
theorem shifted_centroid_rule_cutting_plane_regret {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    (oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (horacle : ∀ hist, IsValidStrongOracle wStar (oracle hist))
    {T' : ℕ} (hT' : T' ≤ T) :
    cuttingPlaneRegret wStar (cuttingPlaneQuery (shiftedCentroidRule d T) oracle)
      (cuttingPlaneResponse (shiftedCentroidRule d T) oracle) T' ≤
      51 * (d : ℝ) +
        (40 / Real.log (10 / 9)) * ((d : ℝ) * Real.log (2 * (T : ℝ)) + 1) := by
  have htraj : ∀ t,
      (∀ pair ∈ cuttingPlaneHistory (shiftedCentroidRule d T) oracle t,
        0 ≤ ⟪wStar - pair.1, pair.2⟫_ℝ) ∧
      cuttingPlaneQuery (shiftedCentroidRule d T) oracle t ∈ unitBall d ∧
      cuttingPlaneResponse (shiftedCentroidRule d T) oracle t ∈ unitSphere d ∧
      0 ≤ ⟪wStar - cuttingPlaneQuery (shiftedCentroidRule d T) oracle t,
        cuttingPlaneResponse (shiftedCentroidRule d T) oracle t⟫_ℝ := by
    intro t; induction t with
    | zero =>
      have h0 : ∀ pair ∈ cuttingPlaneHistory (shiftedCentroidRule d T) oracle 0,
          0 ≤ ⟪wStar - pair.1, pair.2⟫_ℝ := by simp
      have hp0 : cuttingPlaneQuery (shiftedCentroidRule d T) oracle 0 ∈ unitBall d := by
        rw [cuttingPlaneQuery_def]
        exact shiftedCentroidRule_mem_unitBall_of_valid hT hwStar h0
      have hv0 := isValidStrongOracle_iff.mp
        (horacle (cuttingPlaneHistory (shiftedCentroidRule d T) oracle 0)) _ hp0
      rw [cuttingPlaneResponse_def]
      exact ⟨h0, hp0, hv0.1, hv0.2⟩
    | succ t ih =>
      obtain ⟨ht_cut, _, _, ht_vi⟩ := ih
      have ht1_cut : ∀ pair ∈ cuttingPlaneHistory (shiftedCentroidRule d T) oracle (t + 1),
          0 ≤ ⟪wStar - pair.1, pair.2⟫_ℝ := by
        intro pair hmem
        rw [cuttingPlaneHistory_succ, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · exact ht_cut pair hmem
        · rw [← cuttingPlaneQuery_def (shiftedCentroidRule d T) oracle t,
            ← cuttingPlaneResponse_def (shiftedCentroidRule d T) oracle t]
          exact ht_vi
      have hp1 : cuttingPlaneQuery (shiftedCentroidRule d T) oracle (t + 1) ∈ unitBall d := by
        rw [cuttingPlaneQuery_def]
        exact shiftedCentroidRule_mem_unitBall_of_valid hT hwStar ht1_cut
      have hv1 := isValidStrongOracle_iff.mp
        (horacle (cuttingPlaneHistory (shiftedCentroidRule d T) oracle (t + 1))) _ hp1
      rw [cuttingPlaneResponse_def]
      exact ⟨ht1_cut, hp1, hv1.1, hv1.2⟩
  have hp_eq : ∀ t, cuttingPlaneQuery (shiftedCentroidRule d T) oracle t =
      Convex.centroid (knowledgeSetSeq (cuttingPlaneQuery (shiftedCentroidRule d T) oracle)
        (cuttingPlaneResponse (shiftedCentroidRule d T) oracle) t + ((T : ℝ)⁻¹) • unitBall d) :=
    fun t ↦ by
      rw [cuttingPlaneQuery_def, shiftedCentroidRule_def, historyKnowledgeSet_cuttingPlaneHistory]
  have hv_all : ∀ t,
      cuttingPlaneResponse (shiftedCentroidRule d T) oracle t ∈ unitSphere d ∧
      0 ≤ ⟪wStar - cuttingPlaneQuery (shiftedCentroidRule d T) oracle t,
        cuttingPlaneResponse (shiftedCentroidRule d T) oracle t⟫_ℝ :=
    fun t ↦ ⟨(htraj t).2.2.1, (htraj t).2.2.2⟩
  have hprefix :
      cuttingPlaneRegret wStar (cuttingPlaneQuery (shiftedCentroidRule d T) oracle)
        (cuttingPlaneResponse (shiftedCentroidRule d T) oracle) T' ≤
      cuttingPlaneRegret wStar (cuttingPlaneQuery (shiftedCentroidRule d T) oracle)
        (cuttingPlaneResponse (shiftedCentroidRule d T) oracle) T := by
    rw [cuttingPlaneRegret_def, cuttingPlaneRegret_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT')
      fun t _ _ ↦ (hv_all t).2
  exact hprefix.trans (shifted_centroid_cutting_plane_regret hd hT hwStar hp_eq hv_all)

/-- Contextual recommendation with `O(d log T)` regret (`intro.tex:18, 87`, combining
`thm:reduction` with `thm:dlogt`): running the reduction with `shiftedCentroidRule d T` achieves
deterministic contextual recommendation regret at most
`2 * (51 * d + (40 / Real.log (10 / 9)) * (d * Real.log (2 * T) + 1))`. -/
theorem contextual_rec_shifted_centroid_regret {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar) :
    contextualRecRegret wStar xStar
      (contextualRecOfCuttingPlane (shiftedCentroidRule d T) X xStar) T ≤
      2 * (51 * (d : ℝ) +
        (40 / Real.log (10 / 9)) * ((d : ℝ) * Real.log (2 * (T : ℝ)) + 1)) := by
  have hlog : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith)
  have hlog109 : 0 < Real.log (10 / 9 : ℝ) := Real.log_pos (by norm_num)
  have hpos : 0 ≤ 51 * (d : ℝ) +
      (40 / Real.log (10 / 9)) * ((d : ℝ) * Real.log (2 * (T : ℝ)) + 1) := by positivity
  exact reduction_to_cutting_plane_deterministic hXc hXne hXsub hxStar
    (shiftedCentroidRule d T) hpos fun T' hT' oracle horacle ↦ by
      have h := shifted_centroid_rule_cutting_plane_regret hd hT hwStar oracle horacle hT'
      have hq : cuttingPlaneQuery (shiftedCentroidRule d T) oracle =
          fun k ↦ shiftedCentroidRule d T
            (cuttingPlaneHistory (shiftedCentroidRule d T) oracle k) :=
        funext fun k ↦ cuttingPlaneQuery_def _ _ k
      have hr : cuttingPlaneResponse (shiftedCentroidRule d T) oracle =
          fun k ↦ oracle (cuttingPlaneHistory (shiftedCentroidRule d T) oracle k)
            (shiftedCentroidRule d T (cuttingPlaneHistory (shiftedCentroidRule d T) oracle k)) :=
        funext fun k ↦ by rw [cuttingPlaneResponse_def, cuttingPlaneQuery_def]
      rwa [hq, hr] at h

end HistoryShiftedRule

end Papers.arxiv_2106_04819
