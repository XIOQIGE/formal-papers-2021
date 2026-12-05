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

public import Papers.arxiv_2102_03953.FrameHomotopy

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Circle.Degree

/-!
# Compressed-Curve Winding Numbers and Non-Nullhomotopy of Transformed Loops

Formalization of Section 4 (``, `main.tex` lines 250–392) of Aryaman Gupta
and Simon Rubinstein-Salzedo, *Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$*
(`arXiv:2102.03953v1`, `CC0 1.0`).

Building on the local angle bounds (`Papers.arxiv_2102_03953.Basic`), the triangle locus geometry
and punctured-plane winding number (`Papers.arxiv_2102_03953.TriangleLocus`), and the scaled
isometry compression formula (`Papers.arxiv_2102_03953.FrameHomotopy`), this module establishes:
- ball separation of the cyclic neighborhood $N$ around $\gamma(0)$ (``),
- existence of $t_2 \in (0, \varepsilon)$ with $S_{t_2} \subset \partial B(o, d_{\min})$
  (``),
- containment of the interior of $S_{t_2}$ in $B(o, d_{\min})$ (``) and
  exterior placement of $(J \setminus N) \cap \Pi_{t_2}$ (``),
- endpoint angle bounds and both the acute/right verbatim statement (``) and the
  repaired general-angle condition `0 < q 1 ∨ 1 < q 0` valid for all $\theta \in (0, \pi)$,
- negative winding numbers of the near and far compressed subarcs (``,
  ``), total winding number $-1$ and non-nullhomotopy of the compressed loop
  (``), and non-nullhomotopy of the transformed loop $\gamma'_{t_2}$ in
  $X = \mathbb{R}^n \setminus S^{n-2}_{\mathrm{can}}$ (``), all proved under
  standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_03953.exists_dmin_closedBall_inter_subset_cyclicArc`,
  `Papers.arxiv_2102_03953.exists_t2_triSphere_subset_sphere`,
  `Papers.arxiv_2102_03953.triInterior_subset_closedBall`,
  `Papers.arxiv_2102_03953.inter_triHyperplane_subset_triExterior`,
  `Papers.arxiv_2102_03953.dmin_lt_norm_sub_of_mem_Icc`,
  `Papers.arxiv_2102_03953.notMem_triInterior_of_mem_Icc`.
* `Papers.arxiv_2102_03953.continuousOn_angle_basepoint`,
  `Papers.arxiv_2102_03953.angle_eps_le_thetaSup`,
  `Papers.arxiv_2102_03953.thetaPrimeInf_le_angle_one_sub_eps`,
  `Papers.arxiv_2102_03953.compressMap_scaledIsometry_eps_second_pos_of_le_pi_div_two`,
  `Papers.arxiv_2102_03953.compressMap_scaledIsometry_eps_pos_or_gt_one`,
  `Papers.arxiv_2102_03953.compressMap_scaledIsometry_one_sub_eps_neg_or_gt_one`.
* `Papers.arxiv_2102_03953.compressedPoint`,
  `Papers.arxiv_2102_03953.compressedNearArc`,
  `Papers.arxiv_2102_03953.compressedFarArc`,
  `Papers.arxiv_2102_03953.windingNumberAt_compressedNearArc_neg`,
  `Papers.arxiv_2102_03953.windingNumberAt_compressedFarArc_neg`,
  `Papers.arxiv_2102_03953.windingNumberAt_compress_transformedLoop_eq_neg_one`,
  `Papers.arxiv_2102_03953.not_freeHomotopic_const_compress_transformedLoop`,
  `Papers.arxiv_2102_03953.exists_transformedLoop_not_nullhomotopic`.

## Source correspondence

* Section 4, Lemma 4.4 (``, `main.tex` lines 273–281):
  `exists_dmin_closedBall_inter_subset_cyclicArc`.
* Section 4, Lemma 4.5 (``, `main.tex` lines 283–288):
  `exists_t2_triSphere_subset_sphere`.
* Section 4, Lemma 4.7 (``, `main.tex` lines 294–299):
  `triInterior_subset_closedBall`.
* Section 4, Lemma 4.8 (``, `main.tex` lines 301–306):
  `inter_triHyperplane_subset_triExterior`.
* Section 4, Lemma 4.11 (``, `main.tex` lines 331–350):
  `windingNumberAt_compressedNearArc_neg`.
* Section 4, Lemma 4.13 (``, `main.tex` lines 356–362):
  `compressMap_scaledIsometry_eps_second_pos_of_le_pi_div_two` (acute/right verbatim) and
  `compressMap_scaledIsometry_eps_pos_or_gt_one`,
  `compressMap_scaledIsometry_one_sub_eps_neg_or_gt_one` (general repair for all `θ ∈ (0, π)`).
* Section 4, Lemma 4.14 (``, `main.tex` lines 364–379):
  `windingNumberAt_compressedFarArc_neg`.
* Section 4, Lemma 4.15 (``, `main.tex` lines 381–387):
  `windingNumberAt_compress_transformedLoop_eq_neg_one`,
  `not_freeHomotopic_const_compress_transformedLoop`.
* Section 4, Lemma 4.1 (``, `main.tex` lines 250–254, 389–391):
  `exists_transformedLoop_not_nullhomotopic`.

## Formalization Notes

Lemma 4.13 (``, `main.tex` lines 356–362) asserts
$a_2(P(\gamma'_{t_2}(\varepsilon))) > 0$ unconditionally for every vertex angle
$\theta \in (0, \pi)$; this holds for acute and right angles $\theta \le \pi / 2$
(`compressMap_scaledIsometry_eps_second_pos_of_le_pi_div_two`), whereas for obtuse
$\theta \in (\pi / 2, \pi)$ the second coordinate can be negative while the first satisfies
$a_1(P(\gamma'_{t_2}(\varepsilon))) > 1$. The sharp disjunction
`compressMap_scaledIsometry_eps_pos_or_gt_one` (and its symmetric counterpart at $1 - \varepsilon$)
recovers Lemmas 4.14, 4.15, and 4.1 uniformly for all $\theta \in (0, \pi)$.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace Topology unitInterval

namespace Papers.arxiv_2102_03953

/-! ### Neighborhood ball separation and sphere interior/exterior geometry -/

section BallSeparation

/-- There exists `dmin > 0` such that the intersection of the curve image `γ '' [0, 1]` with the
closed ball of radius `dmin` centered at `γ 0` lies inside the cyclic neighborhood
`cyclicArc γ '' (-ε, ε)`. -/
theorem exists_dmin_closedBall_inter_subset_cyclicArc {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    ∃ dmin > 0, (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆
      cyclicArc γ '' Set.Ioo (-ε) ε := by
  have hK_comp : IsCompact (γ '' Set.Icc ε (1 - ε)) :=
    isCompact_Icc.image_of_continuousOn
      (hcont.mono fun _ ht ↦ ⟨hε0.le.trans ht.1, by linarith [ht.2]⟩)
  have hdisj : Disjoint ({γ 0} : Set (EuclideanSpace ℝ (Fin n))) (γ '' Set.Icc ε (1 - ε)) := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨t, ht, hteq⟩
    exact notMem_cyclicArc_image_Ioo_of_mem_Icc hε0 hεhalf.le hinj ht
      ⟨0, ⟨neg_lt_zero.mpr hε0, hε0⟩, (cyclicArc_zero γ).trans hteq.symm⟩
  obtain ⟨δ, hδ, hsep⟩ :=
    exists_pos_le_norm_sub_of_disjoint_isCompact isCompact_singleton hK_comp hdisj
  refine ⟨δ / 2, by positivity, fun x ⟨hx_img, hx_ball⟩ ↦ ?_⟩
  by_contra hnot
  have hxK : x ∈ γ '' Set.Icc ε (1 - ε) := by
    rw [← image_Icc_diff_cyclicArc_image_Ioo hε0 hεhalf.le hclosed hinj]
    exact ⟨hx_img, hnot⟩
  have hle := hsep (γ 0) rfl x hxK
  rw [norm_sub_rev] at hle
  rw [Metric.mem_closedBall, dist_eq_norm] at hx_ball
  linarith

/-- Any point `γ s` with parameter `s ∈ [ε, 1 - ε]` lies strictly outside the closed ball of
radius `dmin` centered at `γ 0` whenever that ball is captured by `cyclicArc γ '' (-ε, ε)`. -/
theorem dmin_lt_norm_sub_of_mem_Icc {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hinj : Set.InjOn γ (Set.Ico 0 1)) {ε dmin s : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε)
    (hs : s ∈ Set.Icc ε (1 - ε)) :
    dmin < ‖γ s - γ 0‖ := by
  have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0.le.trans hs.1, by linarith [hs.2]⟩
  have hnot_ball : γ s ∉ Metric.closedBall (γ 0) dmin := fun hmem ↦
    notMem_cyclicArc_image_Ioo_of_mem_Icc hε0 hεhalf.le hinj hs (hball ⟨⟨s, hs01, rfl⟩, hmem⟩)
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot_ball
  exact hnot_ball

/-- When `1 ≤ r` and the `dmin`-ball at `γ 0` is contained in `cyclicArc γ '' (-ε, ε)`, there
exists `t₂ ∈ (0, ε)` with `‖γ t₂ - γ 0‖ = dmin / r` and
`triSphere (γ 0) (γ t₂) r θ ⊆ Metric.sphere (γ 0) dmin`. -/
theorem exists_t2_triSphere_subset_sphere {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {ε r θ dmin : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (hr1 : 1 ≤ r) (hd : 0 < dmin)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε) :
    ∃ t₂ ∈ Set.Ioo (0 : ℝ) ε, ‖γ t₂ - γ 0‖ = dmin / r ∧
      triSphere (γ 0) (γ t₂) r θ ⊆ Metric.sphere (γ 0) dmin := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hε_gt : dmin < ‖γ ε - γ 0‖ :=
    dmin_lt_norm_sub_of_mem_Icc hinj hε0 hεhalf hball ⟨le_rfl, by linarith⟩
  have hcont_norm : ContinuousOn (fun s ↦ ‖γ s - γ 0‖) (Set.Icc 0 ε) :=
    ((hcont.mono (t := Set.Icc 0 ε) fun _ hs ↦ ⟨hs.1, by linarith [hs.2]⟩).sub
      continuousOn_const).norm
  have hmem_ivt : dmin / r ∈ Set.Icc ‖γ 0 - γ 0‖ ‖γ ε - γ 0‖ := by
    rw [sub_self, norm_zero]
    exact ⟨div_nonneg hd.le hr.le, (div_le_self hd.le hr1).trans hε_gt.le⟩
  obtain ⟨t₂, ht₂_icc, ht₂_eq⟩ := intermediate_value_Icc hε0.le hcont_norm hmem_ivt
  dsimp only at ht₂_eq
  have ht₂_ne0 : t₂ ≠ 0 := fun h0 ↦ by
    rw [h0, sub_self, norm_zero] at ht₂_eq; linarith [div_pos hd hr]
  have ht₂_neε : t₂ ≠ ε := fun hε ↦ by
    rw [hε] at ht₂_eq; linarith [div_le_self hd.le hr1]
  refine ⟨t₂, ⟨lt_of_le_of_ne ht₂_icc.1 ht₂_ne0.symm, lt_of_le_of_ne ht₂_icc.2 ht₂_neε⟩,
    ht₂_eq, fun q hq ↦ ?_⟩
  rw [triSphere_def, mem_triLocus_iff] at hq
  rw [Metric.mem_sphere, dist_eq_norm, hq.1, ht₂_eq, mul_div_cancel₀ _ hr.ne']

/-- The interior `triInterior o p r θ` inside its ambient hyperplane lies within the closed ball
`Metric.closedBall o dmin` whenever `‖p - o‖ = dmin / r`. -/
theorem triInterior_subset_closedBall {n : ℕ} {o p : EuclideanSpace ℝ (Fin n)} {r θ dmin : ℝ}
    (hr : 0 < r) (hd : 0 < dmin) (hp : ‖p - o‖ = dmin / r) :
    triInterior o p r θ ⊆ Metric.closedBall o dmin := by
  intro q hq
  rw [mem_triInterior_iff] at hq
  have hpyth := norm_sub_sq_eq_of_mem_triHyperplane hq.1
  have hlt_sq : ‖q - triCenter o p r θ‖ ^ 2 < (triRadius o p r θ) ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (q - triCenter o p r θ), hq.2]) hq.2
  have hrad_sum : (triRadius o p r θ) ^ 2 + (r * Real.cos θ * ‖p - o‖) ^ 2 =
      (r * ‖p - o‖) ^ 2 := by
    rw [triRadius_def]; nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (r * ‖p - o‖)]
  have hrp : r * ‖p - o‖ = dmin := by rw [hp, mul_div_cancel₀ _ hr.ne']
  have hq_sq : ‖q - o‖ ^ 2 < dmin ^ 2 := by rw [← hrp]; linarith
  rw [Metric.mem_closedBall, dist_eq_norm]
  nlinarith [norm_nonneg (q - o)]

/-- Any point of `γ '' [0, 1] \ N` intersecting the ambient hyperplane `triHyperplane` lies in the
exterior `triExterior` when `γ` avoids `triSphere` and the `dmin`-ball around `γ 0` is contained
in `N`. -/
theorem inter_triHyperplane_subset_triExterior {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {N : Set (EuclideanSpace ℝ (Fin n))} {t₂ r θ dmin : ℝ}
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ N) (hr : 0 < r) (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) (hd : 0 < dmin) (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    ((γ '' Set.Icc 0 1) \ N) ∩ triHyperplane (γ 0) (γ t₂) r θ ⊆
      triExterior (γ 0) (γ t₂) r θ := by
  have ht₂_ne : γ t₂ ≠ γ 0 := fun h ↦ by
    rw [h, sub_self, norm_zero] at hp; linarith [div_pos hd hr]
  rintro q ⟨⟨⟨s, hs, rfl⟩, hnotN⟩, hhyp⟩
  rw [mem_triExterior_iff]
  refine ⟨hhyp, ?_⟩
  rcases lt_trichotomy ‖γ s - triCenter (γ 0) (γ t₂) r θ‖ (triRadius (γ 0) (γ t₂) r θ) with
    hlt | heq | hgt
  · have hmem_ball := triInterior_subset_closedBall hr hd hp (mem_triInterior_iff.mpr ⟨hhyp, hlt⟩)
    exact (hnotN (hball ⟨⟨s, hs, rfl⟩, hmem_ball⟩)).elim
  · exact (havoid s hs
      ((mem_triSphere_iff_hyperplane_norm ht₂_ne hr hθ0 hθpi).mpr ⟨hhyp, heq⟩)).elim
  · exact hgt

/-- No curve point `γ s` with `s ∈ [ε, 1 - ε]` lies in `triInterior (γ 0) (γ t₂) r θ`. -/
theorem notMem_triInterior_of_mem_Icc {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hinj : Set.InjOn γ (Set.Ico 0 1)) {ε t₂ r θ dmin s : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (hr : 0 < r) (hd : 0 < dmin) (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε)
    (hs : s ∈ Set.Icc ε (1 - ε)) :
    γ s ∉ triInterior (γ 0) (γ t₂) r θ := fun hmem ↦ by
  have hle : ‖γ s - γ 0‖ ≤ dmin := by
    have := triInterior_subset_closedBall hr hd hp hmem
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  linarith [dmin_lt_norm_sub_of_mem_Icc hinj hε0 hεhalf hball hs]

end BallSeparation

/-! ### Angle continuity, endpoint bounds, and compressed endpoint location -/

section EndpointLocation

/-- Continuity of the vertex angle `s ↦ ∠ (γ t₂) (γ 0) (γ s)` on `(0, 1)` along a simple closed
curve. -/
theorem continuousOn_angle_basepoint {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {t₂ : ℝ} (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun s ↦ ∠ (γ t₂) (γ 0) (γ s)) (Set.Ioo 0 1) := by
  have ht₂_pos : 0 < ‖γ t₂ - γ 0‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (jordanParam_ne_basepoint hinj ht₂))
  have hγ_cont : ContinuousOn (fun s ↦ γ s - γ 0) (Set.Ioo 0 1) :=
    (hcont.mono Set.Ioo_subset_Icc_self).sub continuousOn_const
  exact Real.continuous_arccos.comp_continuousOn
    ((continuousOn_const.inner hγ_cont).div (continuousOn_const.mul hγ_cont.norm) fun s hs ↦
      mul_ne_zero ht₂_pos.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
        (jordanParam_ne_basepoint hinj hs))))

/-- Continuity extends the supremum bound `∠ (γ t₂) (γ 0) (γ s) ≤ thetaSup γ ε` to the endpoint
`s = ε`. -/
theorem angle_eps_le_thetaSup {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {ε t₂ : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε) :
    ∠ (γ t₂) (γ 0) (γ ε) ≤ thetaSup γ ε := by
  have hca : ContinuousAt (fun s ↦ ∠ (γ t₂) (γ 0) (γ s)) ε :=
    (continuousOn_angle_basepoint hcont hinj ⟨ht₂.1, by linarith [ht₂.2]⟩).continuousAt
      (isOpen_Ioo.mem_nhds ⟨hε0, by linarith⟩)
  refine le_of_tendsto (hca.continuousWithinAt (s := Set.Iio ε)).tendsto ?_
  filter_upwards [Ioo_mem_nhdsLT hε0] with s hs
  exact angle_le_thetaSup γ ht₂ hs

/-- Continuity extends the infimum bound `thetaPrimeInf γ ε ≤ ∠ (γ t₂) (γ 0) (γ s)` to the endpoint
`s = 1 - ε`. -/
theorem thetaPrimeInf_le_angle_one_sub_eps {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hinj : Set.InjOn γ (Set.Ico 0 1))
    {ε t₂ : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε) :
    thetaPrimeInf γ ε ≤ ∠ (γ t₂) (γ 0) (γ (1 - ε)) := by
  have hca : ContinuousAt (fun s ↦ ∠ (γ t₂) (γ 0) (γ s)) (1 - ε) :=
    (continuousOn_angle_basepoint hcont hinj ⟨ht₂.1, by linarith [ht₂.2]⟩).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  refine ge_of_tendsto (hca.continuousWithinAt (s := Set.Ioi (1 - ε))).tendsto ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 1 - ε < 1)] with s hs
  rw [EuclideanGeometry.angle_comm]
  exact thetaPrimeInf_le_angle γ hs ht₂

private lemma triRadius_eq_dmin_mul_sin {n : ℕ} {o p : EuclideanSpace ℝ (Fin n)}
    {r θ dmin : ℝ} (hr : 0 < r) (hp : ‖p - o‖ = dmin / r) :
    triRadius o p r θ = dmin * Real.sin θ := by
  rw [triRadius_def, hp]; field_simp [hr.ne']

/-- Acute and right-angle endpoint positivity: when `θ ≤ π / 2`, the second compressed coordinate
at `γ ε` is strictly positive. -/
theorem compressMap_scaledIsometry_eps_second_pos_of_le_pi_div_two {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hinj : Set.InjOn γ (Set.Ico 0 1)) {A : Matrix (Fin n) (Fin n) ℝ} {ε t₂ r θ dmin : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθhalf : θ ≤ Real.pi / 2) (hd : 0 < dmin) (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε)
    (hsup : thetaSup γ ε < θ) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn) :
    0 < compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ (γ ε)) 1 := by
  have hθpi : θ < Real.pi := by linarith [Real.pi_pos]
  have ht₂_ne : γ t₂ ≠ γ 0 := jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hρ : 1 < ‖γ ε - γ 0‖ / dmin :=
    (one_lt_div hd).mpr (dmin_lt_norm_sub_of_mem_Icc hinj hε0 hεhalf hball ⟨le_rfl, by linarith⟩)
  have hα_lt : ∠ (γ t₂) (γ 0) (γ ε) < θ :=
    (angle_eps_le_thetaSup hcont hinj hε0 hεhalf ht₂).trans_lt hsup
  have hcos_gt : Real.cos θ < Real.cos (∠ (γ t₂) (γ 0) (γ ε)) :=
    Real.strictAntiOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, hα_lt.le.trans hθpi.le⟩
      ⟨hθ0.le, hθpi.le⟩ hα_lt
  have hcos_θ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθhalf⟩
  rw [compressMap_scaledIsometry_eq hn ht₂_ne hr hθ0 hθpi hA hAu, triRadius_eq_dmin_mul_sin hr hp]
  change 0 < (‖γ ε - γ 0‖ / (dmin * Real.sin θ)) * Real.cos (∠ (γ t₂) (γ 0) (γ ε)) -
      Real.cos θ / Real.sin θ
  rw [show (‖γ ε - γ 0‖ / (dmin * Real.sin θ)) * Real.cos (∠ (γ t₂) (γ 0) (γ ε)) -
      Real.cos θ / Real.sin θ =
      ((‖γ ε - γ 0‖ / dmin) * Real.cos (∠ (γ t₂) (γ 0) (γ ε)) - Real.cos θ) / Real.sin θ by
      field_simp [hd.ne', hsin.ne']]
  exact div_pos (by nlinarith) hsin

/-- General repaired endpoint location at `γ ε` for all `θ ∈ (0, π)`: either the second compressed
coordinate is positive or the first exceeds `1`. -/
theorem compressMap_scaledIsometry_eps_pos_or_gt_one {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hinj : Set.InjOn γ (Set.Ico 0 1)) {A : Matrix (Fin n) (Fin n) ℝ} {ε t₂ r θ dmin : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hd : 0 < dmin) (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε)
    (hsup : thetaSup γ ε < θ) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn) :
    0 < compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ (γ ε)) 1 ∨
      1 < compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ (γ ε)) 0 := by
  have ht₂_ne : γ t₂ ≠ γ 0 := jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hρ : 1 < ‖γ ε - γ 0‖ / dmin :=
    (one_lt_div hd).mpr (dmin_lt_norm_sub_of_mem_Icc hinj hε0 hεhalf hball ⟨le_rfl, by linarith⟩)
  set α := ∠ (γ t₂) (γ 0) (γ ε)
  have hα_lt : α < θ := (angle_eps_le_thetaSup hcont hinj hε0 hεhalf ht₂).trans_lt hsup
  rw [compressMap_scaledIsometry_eq hn ht₂_ne hr hθ0 hθpi hA hAu, triRadius_eq_dmin_mul_sin hr hp]
  rcases le_or_gt α (Real.pi / 2) with hle | hgt
  · left
    change 0 < (‖γ ε - γ 0‖ / (dmin * Real.sin θ)) * Real.cos α - Real.cos θ / Real.sin θ
    have hcos_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, EuclideanGeometry.angle_nonneg (γ t₂) (γ 0) (γ ε)], hle⟩
    have hcos_gt : Real.cos θ < Real.cos α :=
      Real.strictAntiOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, hα_lt.le.trans hθpi.le⟩
        ⟨hθ0.le, hθpi.le⟩ hα_lt
    rw [show (‖γ ε - γ 0‖ / (dmin * Real.sin θ)) * Real.cos α - Real.cos θ / Real.sin θ =
        ((‖γ ε - γ 0‖ / dmin) * Real.cos α - Real.cos θ) / Real.sin θ by
        field_simp [hd.ne', hsin.ne']]
    exact div_pos (by nlinarith) hsin
  · right
    change 1 < (‖γ ε - γ 0‖ / (dmin * Real.sin θ)) * Real.sin α
    have hsin_gt : Real.sin θ < Real.sin α := by
      rw [← Real.cos_sub_pi_div_two θ, ← Real.cos_sub_pi_div_two α]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    rw [show (‖γ ε - γ 0‖ / (dmin * Real.sin θ)) * Real.sin α =
        ((‖γ ε - γ 0‖ / dmin) * Real.sin α) / Real.sin θ by field_simp [hd.ne', hsin.ne'],
      one_lt_div hsin]
    nlinarith

/-- Symmetric endpoint location at `γ (1 - ε)` for all `θ ∈ (0, π)`: either the second compressed
coordinate is negative or the first exceeds `1`. -/
theorem compressMap_scaledIsometry_one_sub_eps_neg_or_gt_one {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hinj : Set.InjOn γ (Set.Ico 0 1)) {A : Matrix (Fin n) (Fin n) ℝ} {ε t₂ r θ dmin : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hd : 0 < dmin) (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε)
    (hinf : θ < thetaPrimeInf γ ε) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn) :
    compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ (γ (1 - ε))) 1 < 0 ∨
      1 < compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ (γ (1 - ε))) 0 := by
  have ht₂_ne : γ t₂ ≠ γ 0 := jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hρ : 1 < ‖γ (1 - ε) - γ 0‖ / dmin :=
    (one_lt_div hd).mpr (dmin_lt_norm_sub_of_mem_Icc hinj hε0 hεhalf hball ⟨by linarith, le_rfl⟩)
  set α := ∠ (γ t₂) (γ 0) (γ (1 - ε))
  have hα_gt : θ < α := hinf.trans_le (thetaPrimeInf_le_angle_one_sub_eps hcont hinj hε0 hεhalf ht₂)
  rw [compressMap_scaledIsometry_eq hn ht₂_ne hr hθ0 hθpi hA hAu, triRadius_eq_dmin_mul_sin hr hp]
  rcases le_or_gt (Real.pi / 2) α with hge | hlt
  · left
    change (‖γ (1 - ε) - γ 0‖ / (dmin * Real.sin θ)) * Real.cos α - Real.cos θ / Real.sin θ < 0
    have hcos_np : Real.cos α ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (by linarith [Real.pi_pos, EuclideanGeometry.angle_le_pi (γ t₂) (γ 0) (γ (1 - ε))])
    have hcos_lt : Real.cos α < Real.cos θ :=
      Real.strictAntiOn_cos ⟨hθ0.le, hθpi.le⟩
        ⟨hθ0.le.trans hα_gt.le, EuclideanGeometry.angle_le_pi _ _ _⟩ hα_gt
    rw [show (‖γ (1 - ε) - γ 0‖ / (dmin * Real.sin θ)) * Real.cos α - Real.cos θ / Real.sin θ =
        ((‖γ (1 - ε) - γ 0‖ / dmin) * Real.cos α - Real.cos θ) / Real.sin θ by
        field_simp [hd.ne', hsin.ne']]
    exact div_neg_of_neg_of_pos (by nlinarith) hsin
  · right
    change 1 < (‖γ (1 - ε) - γ 0‖ / (dmin * Real.sin θ)) * Real.sin α
    have hsin_gt : Real.sin θ < Real.sin α :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], hlt.le⟩ hα_gt
    rw [show (‖γ (1 - ε) - γ 0‖ / (dmin * Real.sin θ)) * Real.sin α =
        ((‖γ (1 - ε) - γ 0‖ / dmin) * Real.sin α) / Real.sin θ by field_simp [hd.ne', hsin.ne'],
      one_lt_div hsin]
    nlinarith

end EndpointLocation

/-! ### Compressed subarcs, winding numbers, and non-nullhomotopy -/

section CompressedWinding

private lemma cyclicArc_notMem_triSphere {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {t₂ r θ ε u : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ)
    (hu : u ∈ Set.Icc (-ε) ε) :
    cyclicArc γ u ∉ triSphere (γ 0) (γ t₂) r θ := by
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [cyclicArc_of_nonneg γ hu0]; exact havoid u ⟨hu0, by linarith [hu.2]⟩
  · rw [cyclicArc_of_neg γ hu0]; exact havoid (u + 1) ⟨by linarith [hu.1], by linarith⟩

/-- Compressed point `P(I_{t₂}(γ(s)))` in the punctured plane `ℝ² \ {(1, 0)}`. -/
noncomputable def compressedPoint {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ} {t₂ r θ s : ℝ} (ht₂_ne : γ t₂ ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    puncturedPlaneAt !₂[1, 0] :=
  ⟨compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ (γ s)),
    (compressMap_mem_puncturedPlaneAt_one_zero_iff hn _).mpr
      ((scaledIsometry_mem_canonicalSphereCompl_iff hn ht₂_ne hr hθ0 hθpi hA hAu _).mpr havoid)⟩

/-- Definitional unfolding of `compressedPoint`. -/
theorem compressedPoint_def {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ} {t₂ r θ s : ℝ} (ht₂_ne : γ t₂ ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu havoid =
      ⟨compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ (γ s)),
        (compressMap_mem_puncturedPlaneAt_one_zero_iff hn _).mpr
          ((scaledIsometry_mem_canonicalSphereCompl_iff hn ht₂_ne hr hθ0 hθpi hA hAu _).mpr
            havoid)⟩ := by
  rfl

@[simp, grind =]
theorem coe_compressedPoint {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {A : Matrix (Fin n) (Fin n) ℝ} {t₂ r θ s : ℝ} (ht₂_ne : γ t₂ ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    (compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu havoid : EuclideanSpace ℝ (Fin 2)) =
      compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ (γ s)) := by
  rfl

private lemma continuous_scaledIsometry_fixed {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {o p : EuclideanSpace ℝ (Fin n)} {r θ : ℝ} :
    Continuous (scaledIsometry A o p r θ) := by
  have heq : scaledIsometry A o p r θ =
      fun x ↦ (triRadius o p r θ)⁻¹ • A.toEuclideanLin (x - triCenter o p r θ) :=
    funext (scaledIsometry_def A o p r θ)
  rw [heq]
  exact (A.toEuclideanLin.continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const)).const_smul (triRadius o p r θ)⁻¹

/-- Compressed near arc `P ∘ γ'_{t₂}|_{[1 - ε, ε]}` in `ℝ² \ {(1, 0)}` parametrized via
`cyclicArc γ` on `u(τ) = (2 * τ - 1) * ε ∈ [-ε, ε]`. -/
noncomputable def compressedNearArc {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} {t₂ r θ ε : ℝ} (ht₂_ne : γ t₂ ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ)
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    Path
      (compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu
        (havoid (1 - ε) ⟨by linarith, by linarith⟩))
      (compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu
        (havoid ε ⟨hε0.le, by linarith⟩)) where
  toFun τ :=
    ⟨compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
        (cyclicArc γ ((2 * (τ : ℝ) - 1) * ε))),
      (compressMap_mem_puncturedPlaneAt_one_zero_iff hn _).mpr
        ((scaledIsometry_mem_canonicalSphereCompl_iff hn ht₂_ne hr hθ0 hθpi hA hAu _).mpr
          (cyclicArc_notMem_triSphere hε0 hεhalf havoid
            ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.2]⟩))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous (fun τ : I ↦ cyclicArc γ ((2 * (τ : ℝ) - 1) * ε)) :=
      (continuousOn_cyclicArc_Icc hε0.le (by linarith) hcont hclosed).comp_continuous
        (by fun_prop) fun τ ↦ ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.2]⟩
    exact (continuous_compressMap hn).comp (continuous_scaledIsometry_fixed.comp hc)
  source' := Subtype.ext (by
    change compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
      (cyclicArc γ ((2 * (0 : ℝ) - 1) * ε))) = _
    rw [show (2 * (0 : ℝ) - 1) * ε = -ε by ring, cyclicArc_of_neg γ (neg_lt_zero.mpr hε0),
      show -ε + 1 = 1 - ε by ring, coe_compressedPoint])
  target' := Subtype.ext (by
    change compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
      (cyclicArc γ ((2 * (1 : ℝ) - 1) * ε))) = _
    rw [show (2 * (1 : ℝ) - 1) * ε = ε by ring, cyclicArc_of_nonneg γ hε0.le, coe_compressedPoint])

/-- Definitional unfolding of `compressedNearArc` in `ℝ²`. -/
theorem compressedNearArc_def {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} {t₂ r θ ε : ℝ} (ht₂_ne : γ t₂ ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ)
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    (fun τ : I ↦ (compressedNearArc hn hcont hclosed ht₂_ne hr hθ0 hθpi hA hAu havoid
        hε0 hεhalf τ : EuclideanSpace ℝ (Fin 2))) =
      fun τ : I ↦ compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
        (cyclicArc γ ((2 * (τ : ℝ) - 1) * ε))) := by
  rfl

@[simp, grind =]
theorem coe_compressedNearArc_apply {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} {t₂ r θ ε : ℝ} (ht₂_ne : γ t₂ ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ)
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (τ : I) :
    (compressedNearArc hn hcont hclosed ht₂_ne hr hθ0 hθpi hA hAu havoid
        hε0 hεhalf τ : EuclideanSpace ℝ (Fin 2)) =
      compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
        (cyclicArc γ ((2 * (τ : ℝ) - 1) * ε))) := by
  rfl

/-- Compressed far arc `P ∘ γ'_{t₂}|_{[ε, 1 - ε]}` in `ℝ² \ {(1, 0)}` parametrized on
`s(τ) = ε + τ * (1 - 2 * ε) ∈ [ε, 1 - ε]`. -/
noncomputable def compressedFarArc {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    {A : Matrix (Fin n) (Fin n) ℝ} {t₂ r θ ε : ℝ} (ht₂_ne : γ t₂ ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ)
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    Path
      (compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu
        (havoid ε ⟨hε0.le, by linarith⟩))
      (compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu
        (havoid (1 - ε) ⟨by linarith, by linarith⟩)) where
  toFun τ :=
    ⟨compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
        (γ (ε + (τ : ℝ) * (1 - 2 * ε)))),
      (compressMap_mem_puncturedPlaneAt_one_zero_iff hn _).mpr
        ((scaledIsometry_mem_canonicalSphereCompl_iff hn ht₂_ne hr hθ0 hθpi hA hAu _).mpr
          (havoid _ ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.2]⟩))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous (fun τ : I ↦ γ (ε + (τ : ℝ) * (1 - 2 * ε))) :=
      hcont.comp_continuous (by fun_prop) fun τ ↦ ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.2]⟩
    exact (continuous_compressMap hn).comp (continuous_scaledIsometry_fixed.comp hc)
  source' := Subtype.ext (by
    change compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
      (γ (ε + (0 : ℝ) * (1 - 2 * ε)))) = _
    simp)
  target' := Subtype.ext (by
    change compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
      (γ (ε + (1 : ℝ) * (1 - 2 * ε)))) = _
    rw [show ε + (1 : ℝ) * (1 - 2 * ε) = 1 - ε by ring, coe_compressedPoint])

/-- Definitional unfolding of `compressedFarArc` in `ℝ²`. -/
theorem compressedFarArc_def {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    {A : Matrix (Fin n) (Fin n) ℝ} {t₂ r θ ε : ℝ} (ht₂_ne : γ t₂ ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ)
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) :
    (fun τ : I ↦ (compressedFarArc hn hcont ht₂_ne hr hθ0 hθpi hA hAu havoid
        hε0 hεhalf τ : EuclideanSpace ℝ (Fin 2))) =
      fun τ : I ↦ compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
        (γ (ε + (τ : ℝ) * (1 - 2 * ε)))) := by
  rfl

@[simp, grind =]
theorem coe_compressedFarArc_apply {n : ℕ} (hn : 2 ≤ n) {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    {A : Matrix (Fin n) (Fin n) ℝ} {t₂ r θ ε : ℝ} (ht₂_ne : γ t₂ ≠ γ 0) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ)
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (τ : I) :
    (compressedFarArc hn hcont ht₂_ne hr hθ0 hθpi hA hAu havoid
        hε0 hεhalf τ : EuclideanSpace ℝ (Fin 2)) =
      compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
        (γ (ε + (τ : ℝ) * (1 - 2 * ε)))) := by
  rfl

private noncomputable def oneZero : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

private lemma radialToCircleAt_norm_pos (p : EuclideanSpace ℝ (Fin 2)) (q : puncturedPlaneAt p) :
    0 < ‖(((q.1 - p) 0 : ℝ) : ℂ) + (((q.1 - p) 1 : ℝ) : ℂ) * Complex.I‖ := by
  rw [norm_pos_iff]
  intro h
  apply (mem_puncturedPlaneAt_iff p q.1).mp q.2
  exact sub_eq_zero.mp (by
    ext i; fin_cases i
    · simpa using congrArg Complex.re h
    · simpa using congrArg Complex.im h)

private lemma arg_pos_and_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < Complex.arg z ∧ Complex.arg z < Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h ↦
      hz.ne' (Complex.arg_eq_zero_iff.mp h.symm).2,
    Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩

private lemma exists_int_sub_eq_mul_two_pi_of_circle_exp_eq {a b : ℝ}
    (h : Circle.exp a = Circle.exp b) :
    ∃ k : ℤ, a - b = (k : ℝ) * (2 * Real.pi) := by
  have hc : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
    simpa [Circle.coe_exp] using congrArg (fun z : Circle ↦ (z : ℂ)) h
  have hone : Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hc, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hone
  exact ⟨k, by simpa [mul_assoc] using congrArg Complex.im hk⟩

private lemma rotated_radial_re_im {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    {o p x : EuclideanSpace ℝ (Fin n)} {r θ dmin : ℝ} (hp_ne : p ≠ o) (hr : 0 < r)
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hd : 0 < dmin) (hp : ‖p - o‖ = dmin / r)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖p - o‖⁻¹ • (p - o)) = lastBasisVec hn)
    (q : puncturedPlaneAt !₂[1, 0])
    (hq : q.1 = compressMap hn (scaledIsometry A o p r θ x)) :
    let normW := ‖(((q.1 - oneZero) 0 : ℝ) : ℂ) + (((q.1 - oneZero) 1 : ℝ) : ℂ) * Complex.I‖
    ((Circle.exp (θ + Real.pi / 2) * radialToCircleAt !₂[1, 0] q : Circle) : ℂ).im =
        ((‖x - o‖ / (dmin * Real.sin θ)) * Real.sin (∠ p o x - θ)) / normW ∧
      (x = o →
        ((Circle.exp (θ + Real.pi / 2) * radialToCircleAt !₂[1, 0] q : Circle) : ℂ).re =
          (1 / Real.sin θ) / normW) := by
  intro normW
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hnormW : 0 < normW := radialToCircleAt_norm_pos oneZero q
  have hcre : ((Circle.exp (θ + Real.pi / 2) : Circle) : ℂ).re = -Real.sin θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_add_pi_div_two]
  have hcim : ((Circle.exp (θ + Real.pi / 2) : Circle) : ℂ).im = Real.cos θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_add_pi_div_two]
  have hq_eq := compressMap_scaledIsometry_eq hn hp_ne hr hθ0 hθpi hA hAu x
  rw [triRadius_eq_dmin_mul_sin hr hp] at hq_eq
  have hq0 : (q.1 - oneZero) 0 = (‖x - o‖ / (dmin * Real.sin θ)) * Real.sin (∠ p o x) - 1 := by
    change q.1 0 - 1 = _; simp [hq, hq_eq]
  have hq1 : (q.1 - oneZero) 1 =
      (‖x - o‖ / (dmin * Real.sin θ)) * Real.cos (∠ p o x) - Real.cos θ / Real.sin θ := by
    change q.1 1 - 0 = _; simp [hq, hq_eq]
  have hre_r : ((radialToCircleAt !₂[1, 0] q : Circle) : ℂ).re = (q.1 - oneZero) 0 / normW :=
    radialToCircleAt_coe_re oneZero q
  have him_r : ((radialToCircleAt !₂[1, 0] q : Circle) : ℂ).im = (q.1 - oneZero) 1 / normW :=
    radialToCircleAt_coe_im oneZero q
  have hz_re : ((Circle.exp (θ + Real.pi / 2) * radialToCircleAt !₂[1, 0] q : Circle) : ℂ).re =
      ((-Real.sin θ) * (q.1 - oneZero) 0 - Real.cos θ * (q.1 - oneZero) 1) / normW := by
    change ((Circle.exp (θ + Real.pi / 2) : ℂ) * (radialToCircleAt !₂[1, 0] q : ℂ)).re = _
    rw [Complex.mul_re, hcre, hcim, hre_r, him_r]; ring
  have hz_im : ((Circle.exp (θ + Real.pi / 2) * radialToCircleAt !₂[1, 0] q : Circle) : ℂ).im =
      ((-Real.sin θ) * (q.1 - oneZero) 1 + Real.cos θ * (q.1 - oneZero) 0) / normW := by
    change ((Circle.exp (θ + Real.pi / 2) : ℂ) * (radialToCircleAt !₂[1, 0] q : ℂ)).im = _
    rw [Complex.mul_im, hcre, hcim, hre_r, him_r]; ring
  refine ⟨?_, fun hx ↦ ?_⟩
  · rw [hz_im, hq0, hq1, Real.sin_sub]
    field_simp [hnormW.ne', hd.ne', hsin.ne']; ring
  · subst hx
    rw [hz_re, hq0, hq1, sub_self, norm_zero, zero_div, zero_mul, zero_sub]
    have hsc := Real.sin_sq_add_cos_sq θ
    field_simp [hnormW.ne', hsin.ne']; linarith

private lemma angleChange_compressedNearArc_eq {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) {A : Matrix (Fin n) (Fin n) ℝ}
    {ε t₂ r θ dmin : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hd : 0 < dmin)
    (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hsup : thetaSup γ ε < θ) (hinf : θ < thetaPrimeInf γ ε)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    let ht₂_ne := jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩
    let cθ := Circle.exp (θ + Real.pi / 2)
    let p_minus := compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu
      (havoid (1 - ε) ⟨by linarith, by linarith⟩)
    let p_plus := compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu
      (havoid ε ⟨hε0.le, by linarith⟩)
    let z_minus : Circle := cθ * radialToCircleAt !₂[1, 0] p_minus
    let z_plus : Circle := cθ * radialToCircleAt !₂[1, 0] p_plus
    Circle.angleChange
        ((compressedNearArc hn hcont hclosed ht₂_ne hr hθ0 hθpi hA hAu havoid
            hε0 hεhalf).map (radialToCircleAt !₂[1, 0]).continuous) =
        Complex.arg (z_plus : ℂ) - Complex.arg (z_minus : ℂ) ∧
      (0 < Complex.arg (z_minus : ℂ) ∧ Complex.arg (z_minus : ℂ) < Real.pi) ∧
      (-Real.pi < Complex.arg (z_plus : ℂ) ∧ Complex.arg (z_plus : ℂ) < 0) := by
  intro ht₂_ne cθ p_minus p_plus z_minus z_plus
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  set α := (compressedNearArc hn hcont hclosed ht₂_ne hr hθ0 hθpi hA hAu havoid
    hε0 hεhalf).map (radialToCircleAt !₂[1, 0]).continuous
  set β := (Path.refl cθ).mul α
  have hβ_im_pos : ∀ {u : ℝ} (hu : u ∈ Set.Ico (-ε) 0) (q : puncturedPlaneAt !₂[1, 0]),
      q.1 = compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ (cyclicArc γ u)) →
      0 < ((cθ * radialToCircleAt !₂[1, 0] q : Circle) : ℂ).im := by
    intro u hu q hq
    rw [(rotated_radial_re_im hn ht₂_ne hr hθ0 hθpi hd hp hA hAu q hq).1]
    have hu1 : u + 1 ∈ Set.Ico (1 - ε) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hx_eq : cyclicArc γ u = γ (u + 1) := cyclicArc_of_neg γ hu.2
    have hx_pos : 0 < ‖cyclicArc γ u - γ 0‖ := by
      rw [hx_eq]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr
        (jordanParam_ne_basepoint hinj ⟨by linarith [hu1.1], hu1.2⟩))
    have hα_gt : θ < ∠ (γ t₂) (γ 0) (cyclicArc γ u) := by
      rw [hx_eq]
      rcases eq_or_lt_of_le hu1.1 with heq | hlt
      · rw [← heq]
        exact hinf.trans_le (thetaPrimeInf_le_angle_one_sub_eps hcont hinj hε0 hεhalf ht₂)
      · rw [EuclideanGeometry.angle_comm]
        exact hinf.trans_le (thetaPrimeInf_le_angle γ ⟨hlt, hu1.2⟩ ht₂)
    have hsin_diff : 0 < Real.sin (∠ (γ t₂) (γ 0) (cyclicArc γ u) - θ) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hα_gt)
        (by linarith [EuclideanGeometry.angle_le_pi (γ t₂) (γ 0) (cyclicArc γ u)])
    exact div_pos (mul_pos (div_pos hx_pos (mul_pos hd hsin)) hsin_diff)
      (radialToCircleAt_norm_pos oneZero q)
  have hβ_im_neg : ∀ {u : ℝ} (hu : u ∈ Set.Ioc 0 ε) (q : puncturedPlaneAt !₂[1, 0]),
      q.1 = compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ (cyclicArc γ u)) →
      ((cθ * radialToCircleAt !₂[1, 0] q : Circle) : ℂ).im < 0 := by
    intro u hu q hq
    rw [(rotated_radial_re_im hn ht₂_ne hr hθ0 hθpi hd hp hA hAu q hq).1]
    have hx_eq : cyclicArc γ u = γ u := cyclicArc_of_nonneg γ hu.1.le
    have hx_pos : 0 < ‖cyclicArc γ u - γ 0‖ := by
      rw [hx_eq]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr
        (jordanParam_ne_basepoint hinj ⟨hu.1, by linarith [hu.2]⟩))
    have hα_lt : ∠ (γ t₂) (γ 0) (cyclicArc γ u) < θ := by
      rw [hx_eq]
      rcases lt_or_eq_of_le hu.2 with hlt | rfl
      · exact (angle_le_thetaSup γ ht₂ ⟨hu.1, hlt⟩).trans_lt hsup
      · exact (angle_eps_le_thetaSup hcont hinj hε0 hεhalf ht₂).trans_lt hsup
    have hsin_diff : Real.sin (∠ (γ t₂) (γ 0) (cyclicArc γ u) - θ) < 0 := by
      rw [show ∠ (γ t₂) (γ 0) (cyclicArc γ u) - θ = -(θ - ∠ (γ t₂) (γ 0) (cyclicArc γ u)) by ring,
        Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hα_lt)
        (by linarith [EuclideanGeometry.angle_nonneg (γ t₂) (γ 0) (cyclicArc γ u)])
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hx_pos (mul_pos hd hsin))
      hsin_diff) (radialToCircleAt_norm_pos oneZero q)
  have hβ_slit : ∀ τ : I, ((β τ : Circle) : ℂ) ∈ Complex.slitPlane := fun τ ↦ by
    set u : ℝ := (2 * (τ : ℝ) - 1) * ε
    set q := compressedNearArc hn hcont hclosed ht₂_ne hr hθ0 hθpi hA hAu havoid hε0 hεhalf τ
    have hu_icc : u ∈ Set.Icc (-ε) ε := ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.2]⟩
    rcases lt_trichotomy u 0 with hu_lt | hu_eq | hu_gt
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr (hβ_im_pos ⟨hu_icc.1, hu_lt⟩ q rfl).ne')
    · refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      change 0 < ((cθ * radialToCircleAt !₂[1, 0] q : Circle) : ℂ).re
      rw [(rotated_radial_re_im hn ht₂_ne hr hθ0 hθpi hd hp hA hAu q rfl).2
        (by change cyclicArc γ u = γ 0; rw [hu_eq, cyclicArc_zero])]
      exact div_pos (one_div_pos.mpr hsin) (radialToCircleAt_norm_pos oneZero q)
    · exact Complex.mem_slitPlane_iff.mpr (Or.inr (hβ_im_neg ⟨hu_gt, hu_icc.2⟩ q rfl).ne)
  have hθ_cont : Continuous (fun τ : I ↦ Complex.arg ((β τ : Circle) : ℂ)) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hβ_slit τ))
        (continuous_subtype_val.comp β.continuous).continuousAt
  have hch_β : Circle.angleChange β = Complex.arg (z_plus : ℂ) - Complex.arg (z_minus : ℂ) := by
    rw [Circle.angleChange_eq_sub β hθ_cont (fun τ ↦ Circle.exp_arg (β τ))]
    have h0 : β 0 = z_minus := by simp [β, α, z_minus, p_minus]
    have h1 : β 1 = z_plus := by simp [β, α, z_plus, p_plus]
    rw [h0, h1]
  have hch_mul := Circle.angleChange_mul (Path.refl cθ) α
  rw [Circle.angleChange_refl, zero_add] at hch_mul
  have hz_minus_im : 0 < (z_minus : ℂ).im :=
    hβ_im_pos ⟨le_rfl, neg_lt_zero.mpr hε0⟩ p_minus (by
      rw [coe_compressedPoint, cyclicArc_of_neg γ (neg_lt_zero.mpr hε0),
        show -ε + 1 = 1 - ε by ring])
  have hz_plus_im : (z_plus : ℂ).im < 0 :=
    hβ_im_neg ⟨hε0, le_rfl⟩ p_plus (by rw [coe_compressedPoint, cyclicArc_of_nonneg γ hε0.le])
  exact ⟨hch_mul.symm.trans hch_β, arg_pos_and_lt_pi_of_im_pos hz_minus_im,
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr hz_plus_im⟩⟩

/-- The compressed near arc `P ∘ γ'_{t₂}|_{[1 - ε, ε]}` has strictly negative winding number
around `(1, 0)`. -/
theorem windingNumberAt_compressedNearArc_neg {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) {A : Matrix (Fin n) (Fin n) ℝ}
    {ε t₂ r θ dmin : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hd : 0 < dmin)
    (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hsup : thetaSup γ ε < θ) (hinf : θ < thetaPrimeInf γ ε)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    windingNumberAt !₂[1, 0]
      (compressedNearArc hn hcont hclosed
        (jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩)
        hr hθ0 hθpi hA hAu havoid hε0 hεhalf) < 0 := by
  obtain ⟨heq, ⟨hm_pos, _⟩, ⟨_, hp_neg⟩⟩ :=
    angleChange_compressedNearArc_eq hn hcont hclosed hinj hε0 hεhalf ht₂ hr hθ0 hθpi hd hp
      hsup hinf hA hAu havoid
  rw [windingNumberAt_def, heq]
  exact div_neg_of_neg_of_pos (by linarith) Real.two_pi_pos

private lemma angleChange_compressedFarArc_eq {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hinj : Set.InjOn γ (Set.Ico 0 1)) {A : Matrix (Fin n) (Fin n) ℝ}
    {ε t₂ r θ dmin : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hd : 0 < dmin)
    (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    let ht₂_ne := jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩
    let p_minus := compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu
      (havoid (1 - ε) ⟨by linarith, by linarith⟩)
    let p_plus := compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu
      (havoid ε ⟨hε0.le, by linarith⟩)
    Circle.angleChange
        ((compressedFarArc hn hcont ht₂_ne hr hθ0 hθpi hA hAu havoid
            hε0 hεhalf).map (radialToCircleAt !₂[1, 0]).continuous) =
        Complex.arg ((radialToCircleAt !₂[1, 0] p_minus : Circle) : ℂ) -
          Complex.arg ((radialToCircleAt !₂[1, 0] p_plus : Circle) : ℂ) ∧
      ((radialToCircleAt !₂[1, 0] p_plus : Circle) : ℂ) ∈ Complex.slitPlane ∧
      ((radialToCircleAt !₂[1, 0] p_minus : Circle) : ℂ) ∈ Complex.slitPlane := by
  intro ht₂_ne p_minus p_plus
  set α := (compressedFarArc hn hcont ht₂_ne hr hθ0 hθpi hA hAu havoid
    hε0 hεhalf).map (radialToCircleAt !₂[1, 0]).continuous
  have hα_slit : ∀ τ : I, ((α τ : Circle) : ℂ) ∈ Complex.slitPlane := fun τ ↦ by
    refine Complex.mem_slitPlane_iff.mpr ?_
    by_contra! hnot
    rcases hnot with ⟨hre, him⟩
    set q := compressedFarArc hn hcont ht₂_ne hr hθ0 hθpi hA hAu havoid hε0 hεhalf τ
    have hnormW := radialToCircleAt_norm_pos oneZero q
    have hre' : (q.1 - oneZero) 0 /
        ‖(((q.1 - oneZero) 0 : ℝ) : ℂ) + (((q.1 - oneZero) 1 : ℝ) : ℂ) * Complex.I‖ ≤ 0 := by
      have h := radialToCircleAt_coe_re oneZero q
      change ((radialToCircleAt oneZero q : Circle) : ℂ).re ≤ 0 at hre
      rwa [h] at hre
    have him' : (q.1 - oneZero) 1 /
        ‖(((q.1 - oneZero) 0 : ℝ) : ℂ) + (((q.1 - oneZero) 1 : ℝ) : ℂ) * Complex.I‖ = 0 := by
      have h := radialToCircleAt_coe_im oneZero q
      change ((radialToCircleAt oneZero q : Circle) : ℂ).im = 0 at him
      rwa [h] at him
    have hq0_le : q.1 0 ≤ 1 := by
      have := (div_nonpos_iff.mp hre').resolve_left (fun h ↦ hnormW.not_ge h.2) |>.1
      change q.1 0 - 1 ≤ 0 at this; linarith
    have hq1_eq : q.1 1 = 0 := by
      have := (div_eq_zero_iff.mp him').resolve_right hnormW.ne'
      change q.1 1 - 0 = 0 at this; linarith
    have hq0_lt : q.1 0 < 1 := lt_of_le_of_ne hq0_le fun hq0_eq ↦
      (mem_puncturedPlaneAt_iff !₂[1, 0] q.1).mp q.2 (by
        ext i; fin_cases i
        · exact hq0_eq
        · exact hq1_eq)
    have hmem_int : γ (ε + (τ : ℝ) * (1 - 2 * ε)) ∈ triInterior (γ 0) (γ t₂) r θ :=
      (compressMap_scaledIsometry_eq_segment_iff hn ht₂_ne hr hθ0 hθpi hA hAu _).mp
        ⟨hq1_eq, hq0_lt⟩
    exact notMem_triInterior_of_mem_Icc hinj hε0 hεhalf hr hd hp hball
      ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.2]⟩ hmem_int
  have hθ_cont : Continuous (fun τ : I ↦ Complex.arg ((α τ : Circle) : ℂ)) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hα_slit τ))
        (continuous_subtype_val.comp α.continuous).continuousAt
  have h0 : α 0 = radialToCircleAt !₂[1, 0] p_plus := by simp [α, p_plus]
  have h1 : α 1 = radialToCircleAt !₂[1, 0] p_minus := by simp [α, p_minus]
  refine ⟨?_, h0 ▸ hα_slit 0, h1 ▸ hα_slit 1⟩
  rw [Circle.angleChange_eq_sub α hθ_cont (fun τ ↦ Circle.exp_arg (α τ)), h0, h1]

private lemma arg_rotated_identities {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) {A : Matrix (Fin n) (Fin n) ℝ}
    {ε t₂ r θ dmin : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hd : 0 < dmin)
    (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε)
    (hsup : thetaSup γ ε < θ) (hinf : θ < thetaPrimeInf γ ε)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    let ht₂_ne := jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩
    let cθ := Circle.exp (θ + Real.pi / 2)
    let p_minus := compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu
      (havoid (1 - ε) ⟨by linarith, by linarith⟩)
    let p_plus := compressedPoint hn ht₂_ne hr hθ0 hθpi hA hAu
      (havoid ε ⟨hε0.le, by linarith⟩)
    let u_plus := radialToCircleAt !₂[1, 0] p_plus
    let u_minus := radialToCircleAt !₂[1, 0] p_minus
    Complex.arg ((cθ * u_plus : Circle) : ℂ) =
        Complex.arg (u_plus : ℂ) + θ - 3 * Real.pi / 2 ∧
      Complex.arg ((cθ * u_minus : Circle) : ℂ) =
        Complex.arg (u_minus : ℂ) + θ + Real.pi / 2 := by
  intro ht₂_ne cθ p_minus p_plus u_plus u_minus
  obtain ⟨_, ⟨hm_pos, hm_lt⟩, ⟨hp_gt, hp_neg⟩⟩ :=
    angleChange_compressedNearArc_eq hn hcont hclosed hinj hε0 hεhalf ht₂ hr hθ0 hθpi hd hp
      hsup hinf hA hAu havoid
  obtain ⟨_, hp_slit, _⟩ :=
    angleChange_compressedFarArc_eq hn hcont hinj hε0 hεhalf ht₂ hr hθ0 hθpi hd hp hball
      hA hAu havoid
  have hu_plus_lt_pi : Complex.arg (u_plus : ℂ) < Real.pi :=
    Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp hp_slit).imp le_of_lt id)
  have hu_plus_gt : -(Real.pi / 2) < Complex.arg (u_plus : ℂ) := by
    have hnormW := radialToCircleAt_norm_pos oneZero p_plus
    rcases compressMap_scaledIsometry_eps_pos_or_gt_one hn hcont hinj hε0 hεhalf ht₂ hr hθ0 hθpi
        hd hp hball hsup hA hAu with h1 | h0
    · have him : 0 < (u_plus : ℂ).im := by
        rw [radialToCircleAt_coe_im]; exact div_pos (by simpa [p_plus] using h1) hnormW
      linarith [(arg_pos_and_lt_pi_of_im_pos him).1, Real.pi_pos]
    · have hre : 0 < (u_plus : ℂ).re := by
        rw [radialToCircleAt_coe_re]
        refine div_pos ?_ hnormW
        change 0 < p_plus.1 0 - 1; simp only [p_plus, coe_compressedPoint]; linarith
      exact (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).1
  have hu_minus_lt : Complex.arg (u_minus : ℂ) < Real.pi / 2 := by
    have hnormW := radialToCircleAt_norm_pos oneZero p_minus
    rcases compressMap_scaledIsometry_one_sub_eps_neg_or_gt_one hn hcont hinj hε0 hεhalf ht₂
        hr hθ0 hθpi hd hp hball hinf hA hAu with h1 | h0
    · have him : (u_minus : ℂ).im < 0 := by
        rw [radialToCircleAt_coe_im]
        exact div_neg_of_neg_of_pos (by simpa [p_minus] using h1) hnormW
      linarith [Complex.arg_neg_iff.mpr him, Real.pi_pos]
    · have hre : 0 < (u_minus : ℂ).re := by
        rw [radialToCircleAt_coe_re]
        refine div_pos ?_ hnormW
        change 0 < p_minus.1 0 - 1; simp only [p_minus, coe_compressedPoint]; linarith
      exact (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2
  have hu_minus_gt : -Real.pi < Complex.arg (u_minus : ℂ) := Complex.neg_pi_lt_arg _
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  constructor
  · obtain ⟨k, hk⟩ := exists_int_sub_eq_mul_two_pi_of_circle_exp_eq (by
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_comm] :
      Circle.exp (Complex.arg (u_plus : ℂ) + (θ + Real.pi / 2)) =
        Circle.exp (Complex.arg ((cθ * u_plus : Circle) : ℂ)))
    have h1 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith : (0 : ℝ) < k)
    have h2 : k < (2 : ℤ) := by exact_mod_cast (by nlinarith : (k : ℝ) < 2)
    have hk1 : k = 1 := by omega
    rw [hk1, Int.cast_one] at hk; linarith
  · obtain ⟨k, hk⟩ := exists_int_sub_eq_mul_two_pi_of_circle_exp_eq (by
      rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_comm] :
      Circle.exp (Complex.arg (u_minus : ℂ) + (θ + Real.pi / 2)) =
        Circle.exp (Complex.arg ((cθ * u_minus : Circle) : ℂ)))
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith : (-1 : ℝ) < k)
    have h2 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith : (k : ℝ) < 1)
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero] at hk; linarith

/-- The compressed far arc `P ∘ γ'_{t₂}|_{[ε, 1 - ε]}` has strictly negative winding number around
`(1, 0)`. -/
theorem windingNumberAt_compressedFarArc_neg {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) {A : Matrix (Fin n) (Fin n) ℝ}
    {ε t₂ r θ dmin : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hd : 0 < dmin)
    (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε)
    (hsup : thetaSup γ ε < θ) (hinf : θ < thetaPrimeInf γ ε)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    windingNumberAt !₂[1, 0]
      (compressedFarArc hn hcont
        (jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩)
        hr hθ0 hθpi hA hAu havoid hε0 hεhalf) < 0 := by
  obtain ⟨_, ⟨_, hm_lt⟩, ⟨hp_gt, _⟩⟩ :=
    angleChange_compressedNearArc_eq hn hcont hclosed hinj hε0 hεhalf ht₂ hr hθ0 hθpi hd hp
      hsup hinf hA hAu havoid
  obtain ⟨hfar_eq, _, _⟩ :=
    angleChange_compressedFarArc_eq hn hcont hinj hε0 hεhalf ht₂ hr hθ0 hθpi hd hp hball
      hA hAu havoid
  obtain ⟨hid_plus, hid_minus⟩ :=
    arg_rotated_identities hn hcont hclosed hinj hε0 hεhalf ht₂ hr hθ0 hθpi hd hp hball
      hsup hinf hA hAu havoid
  rw [windingNumberAt_def, hfar_eq]
  exact div_neg_of_neg_of_pos (by linarith) Real.two_pi_pos

private def subIntervalPath (a b : I) : Path a b where
  toFun t := ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ),
    ⟨by nlinarith [a.2.1, b.2.1, t.2.1, t.2.2], by nlinarith [a.2.2, b.2.2, t.2.1, t.2.2]⟩⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private lemma homotopic_unitInterval {a b : I} (p q : Path a b) : p.Homotopic q :=
  ⟨{
    toFun s := ⟨(1 - (s.1 : ℝ)) * (p s.2 : ℝ) + (s.1 : ℝ) * (q s.2 : ℝ),
      ⟨by nlinarith [(p s.2).2.1, (q s.2).2.1, s.1.2.1, s.1.2.2],
       by nlinarith [(p s.2).2.2, (q s.2).2.2, s.1.2.1, s.1.2.2]⟩⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have hp : Continuous (fun s : I × I ↦ (p s.2 : ℝ)) :=
        continuous_subtype_val.comp (p.continuous.comp continuous_snd)
      have hq : Continuous (fun s : I × I ↦ (q s.2 : ℝ)) :=
        continuous_subtype_val.comp (q.continuous.comp continuous_snd)
      have hs : Continuous (fun s : I × I ↦ (s.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub hs).mul hp).add (hs.mul hq)
    map_zero_left t := Subtype.ext (by simp)
    map_one_left t := Subtype.ext (by simp)
    prop' τ t ht := by
      rcases ht with rfl | rfl
      · exact Subtype.ext (by simp [p.source, q.source]; ring)
      · exact Subtype.ext (by simp [p.target, q.target]; ring)
  }⟩

/-- The full compressed transformed loop `P ∘ γ'_{t₂}` has winding number `-1` around `(1, 0)`. -/
theorem windingNumberAt_compress_transformedLoop_eq_neg_one {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) {A : Matrix (Fin n) (Fin n) ℝ}
    {ε t₂ r θ dmin : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hd : 0 < dmin)
    (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε)
    (hsup : thetaSup γ ε < θ) (hinf : θ < thetaPrimeInf γ ε)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    windingNumberAt !₂[1, 0]
      ((transformedLoop hn hcont hclosed
          (jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩)
          hr hθ0 hθpi hA hAu havoid).map (compressToPunctured hn).continuous) = -1 := by
  set ht₂_ne := jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩
  set f := (transformedLoop hn hcont hclosed ht₂_ne hr hθ0 hθpi hA hAu havoid).map
    (compressToPunctured hn).continuous
  set α := f.map (radialToCircleAt !₂[1, 0]).continuous
  set a : I := ⟨ε, hε0.le, by linarith⟩
  set b : I := ⟨1 - ε, by linarith, by linarith⟩
  set s1 := (subIntervalPath 0 a).map α.continuous
  set s2 := (subIntervalPath a b).map α.continuous
  set s3 := (subIntervalPath b 1).map α.continuous
  set s3' : Path (α b) (α 0) := s3.cast rfl (α.source.trans α.target.symm)
  have hhom_α : ((subIntervalPath (0 : I) 1).map α.continuous).Homotopic
      ((s1.trans s2).trans s3) := by
    rw [← Path.map_trans, ← Path.map_trans]
    exact (homotopic_unitInterval _ _).map α.toContinuousMap
  have hα_id : ∀ t : I, ((subIntervalPath (0 : I) 1).map α.continuous) t = α t := fun t ↦ by
    change α ⟨(1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * (1 : ℝ), _⟩ = α t
    congr 1; exact Subtype.ext (by simp)
  have hα_split : Circle.angleChange α =
      Circle.angleChange s1 + Circle.angleChange s2 + Circle.angleChange s3 := by
    rw [← Circle.angleChange_congr _ _ hα_id, Circle.angleChange_eq_of_homotopic hhom_α,
      Circle.angleChange_trans, Circle.angleChange_trans]
  have hs3_cast : Circle.angleChange s3' = Circle.angleChange s3 :=
    Circle.angleChange_congr _ _ fun _ ↦ rfl
  have hs31_eq : Circle.angleChange (s3'.trans s1) = Circle.angleChange
      ((compressedNearArc hn hcont hclosed ht₂_ne hr hθ0 hθpi hA hAu havoid
        hε0 hεhalf).map (radialToCircleAt !₂[1, 0]).continuous) := by
    refine Circle.angleChange_congr _ _ fun τ ↦ ?_
    change (s3'.trans s1) τ = radialToCircleAt !₂[1, 0]
      (compressedNearArc hn hcont hclosed ht₂_ne hr hθ0 hθpi hA hAu havoid hε0 hεhalf τ)
    by_cases hτ : (τ : ℝ) ≤ 1 / 2
    · rw [Path.trans_apply, dite_eq_left hτ]
      refine congrArg (radialToCircleAt !₂[1, 0]) (Subtype.ext ?_)
      simp only [f, Path.map_coe, Function.comp_apply, coe_compressToPunctured_apply,
        coe_transformedLoop_apply, coe_compressedNearArc_apply]
      change compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
          (γ ((1 - (2 * (τ : ℝ))) * (1 - ε) + (2 * (τ : ℝ)) * 1))) =
        compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
          (cyclicArc γ ((2 * (τ : ℝ) - 1) * ε)))
      rcases lt_or_eq_of_le hτ with hlt | heq
      · rw [cyclicArc_of_neg γ (by nlinarith)]; congr 3; ring
      · rw [show (2 * (τ : ℝ) - 1) * ε = 0 by rw [heq]; ring, cyclicArc_zero,
          show (1 - 2 * (τ : ℝ)) * (1 - ε) + 2 * (τ : ℝ) * 1 = 1 by rw [heq]; ring, ← hclosed]
    · rw [Path.trans_apply, dite_eq_right hτ]
      refine congrArg (radialToCircleAt !₂[1, 0]) (Subtype.ext ?_)
      simp only [f, Path.map_coe, Function.comp_apply, coe_compressToPunctured_apply,
        coe_transformedLoop_apply, coe_compressedNearArc_apply]
      change compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
          (γ ((1 - (2 * (τ : ℝ) - 1)) * 0 + (2 * (τ : ℝ) - 1) * ε))) =
        compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
          (cyclicArc γ ((2 * (τ : ℝ) - 1) * ε)))
      have hgt : 1 / 2 < (τ : ℝ) := lt_of_not_ge hτ
      rw [cyclicArc_of_nonneg γ (by nlinarith)]; congr 3; ring
  have hs2_eq : Circle.angleChange s2 = Circle.angleChange
      ((compressedFarArc hn hcont ht₂_ne hr hθ0 hθpi hA hAu havoid
        hε0 hεhalf).map (radialToCircleAt !₂[1, 0]).continuous) := by
    refine Circle.angleChange_congr _ _ fun τ ↦ ?_
    change s2 τ = radialToCircleAt !₂[1, 0]
      (compressedFarArc hn hcont ht₂_ne hr hθ0 hθpi hA hAu havoid hε0 hεhalf τ)
    refine congrArg (radialToCircleAt !₂[1, 0]) (Subtype.ext ?_)
    simp only [f, Path.map_coe, Function.comp_apply, coe_compressToPunctured_apply,
      coe_transformedLoop_apply, coe_compressedFarArc_apply]
    change compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
        (γ ((1 - (τ : ℝ)) * ε + (τ : ℝ) * (1 - ε)))) =
      compressMap hn (scaledIsometry A (γ 0) (γ t₂) r θ
        (γ (ε + (τ : ℝ) * (1 - 2 * ε))))
    congr 3; ring
  obtain ⟨hnear_eq, _, _⟩ :=
    angleChange_compressedNearArc_eq hn hcont hclosed hinj hε0 hεhalf ht₂ hr hθ0 hθpi hd hp
      hsup hinf hA hAu havoid
  obtain ⟨hfar_eq, _, _⟩ :=
    angleChange_compressedFarArc_eq hn hcont hinj hε0 hεhalf ht₂ hr hθ0 hθpi hd hp hball
      hA hAu havoid
  obtain ⟨hid_plus, hid_minus⟩ :=
    arg_rotated_identities hn hcont hclosed hinj hε0 hεhalf ht₂ hr hθ0 hθpi hd hp hball
      hsup hinf hA hAu havoid
  have hsum : Circle.angleChange α = -(2 * Real.pi) := by
    have htr : Circle.angleChange s3' + Circle.angleChange s1 =
        Circle.angleChange (s3'.trans s1) := (Circle.angleChange_trans s3' s1).symm
    linarith [hα_split, hs3_cast, htr, hs31_eq, hs2_eq, hnear_eq, hfar_eq, hid_plus, hid_minus]
  rw [windingNumberAt_def, show f.map (radialToCircleAt !₂[1, 0]).continuous = α from rfl, hsum,
    neg_div, div_self Real.two_pi_pos.ne']

/-- The compressed transformed loop `P ∘ γ'_{t₂}` is not freely homotopic through loops to any
constant loop in `ℝ² \ {(1, 0)}`. -/
theorem not_freeHomotopic_const_compress_transformedLoop {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) {A : Matrix (Fin n) (Fin n) ℝ}
    {ε t₂ r θ dmin : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) ε)
    (hr : 0 < r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hd : 0 < dmin)
    (hp : ‖γ t₂ - γ 0‖ = dmin / r)
    (hball : (γ '' Set.Icc 0 1) ∩ Metric.closedBall (γ 0) dmin ⊆ cyclicArc γ '' Set.Ioo (-ε) ε)
    (hsup : thetaSup γ ε < θ) (hinf : θ < thetaPrimeInf γ ε)
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hAu : A.toEuclideanLin (‖γ t₂ - γ 0‖⁻¹ • (γ t₂ - γ 0)) = lastBasisVec hn)
    (havoid : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ triSphere (γ 0) (γ t₂) r θ) :
    ¬ ∃ (y : puncturedPlaneAt !₂[1, 0]) (F : C(I × I, puncturedPlaneAt !₂[1, 0])),
        (∀ s : I, F (0, s) =
          ((transformedLoop hn hcont hclosed
              (jordanParam_ne_basepoint hinj ⟨ht₂.1, by linarith [ht₂.2]⟩)
              hr hθ0 hθpi hA hAu havoid).map (compressToPunctured hn).continuous) s) ∧
        (∀ s : I, F (1, s) = y) ∧ (∀ τ : I, F (τ, 0) = F (τ, 1)) := by
  have hwind := windingNumberAt_compress_transformedLoop_eq_neg_one hn hcont hclosed hinj hε0
    hεhalf ht₂ hr hθ0 hθpi hd hp hball hsup hinf hA hAu havoid
  exact not_freeHomotopic_const_of_windingNumberAt_ne_zero !₂[1, 0] _
    (by rw [hwind]; norm_num)

/-- Assuming `1 ≤ r`, `limsup_{δ → 0⁺} Θ_δ < θ < liminf_{δ → 0⁺} Θ'_δ`, and that `γ` avoids `S_t`
for all `t ∈ (0, 1)`, there exists `t₂ ∈ (0, 1)` such that the transformed loop `γ'_{t₂}` is not
nullhomotopic in `X = ℝ^n \ S^{n-2}_can`. -/
theorem exists_transformedLoop_not_nullhomotopic {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) {r θ : ℝ}
    (hr1 : 1 ≤ r) (hθ0 : 0 < θ) (hθpi : θ < Real.pi)
    (hlim : thetaLimsup γ < θ ∧ θ < thetaPrimeLiminf γ)
    {R : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hR_SO : ∀ t ∈ Set.Ioo (0 : ℝ) 1, R t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hR_vec : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (R t).toEuclideanLin (‖γ t - γ 0‖⁻¹ • (γ t - γ 0)) = lastBasisVec hn)
    (havoid : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      γ s ∉ triSphere (γ 0) (γ t) r θ) :
    ∃ (t₂ : ℝ) (ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1),
      ¬ (transformedLoop hn hcont hclosed (jordanParam_ne_basepoint hinj ht₂)
          (lt_of_lt_of_le zero_lt_one hr1) hθ0 hθpi (hR_SO t₂ ht₂) (hR_vec t₂ ht₂)
          (havoid t₂ ht₂)).Homotopic
        (Path.refl (basepointInCompl hn θ)) := by
  obtain ⟨ε, ⟨hε0, hεhalf⟩, hsup, hinf⟩ := exists_eps_thetaSup_lt_lt_thetaPrimeInf hlim.1 hlim.2
  obtain ⟨dmin, hd, hball⟩ :=
    exists_dmin_closedBall_inter_subset_cyclicArc hcont hclosed hinj hε0 hεhalf
  obtain ⟨t₂, ht₂, hp, _⟩ :=
    exists_t2_triSphere_subset_sphere (θ := θ) hcont hinj hε0 hεhalf hr1 hd hball
  have ht₂01 : t₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht₂.1, by linarith [ht₂.2]⟩
  refine ⟨t₂, ht₂01, fun hnull ↦ ?_⟩
  exact not_freeHomotopic_const_compress_transformedLoop hn hcont hclosed hinj hε0 hεhalf ht₂
    (lt_of_lt_of_le zero_lt_one hr1) hθ0 hθpi hd hp hball hsup hinf
    (hR_SO t₂ ht₂01) (hR_vec t₂ ht₂01) (havoid t₂ ht₂01)
    (freeHomotopic_const_compressToPunctured_of_nullhomotopic hn hnull)

end CompressedWinding

end Papers.arxiv_2102_03953
