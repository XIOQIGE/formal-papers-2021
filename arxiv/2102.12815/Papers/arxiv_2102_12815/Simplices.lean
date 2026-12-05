module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remie Janssen, Leonie van Steijn,
   "Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets", arXiv:2102.12815,
   https://arxiv.org/abs/2102.12815. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Caratheodory
public import Papers.arxiv_2102_12815.ObtuseTriangle
public import TauCeti.Analysis.Convex.Caratheodory

/-!
# Connectedness of Well-Centered Simplices and Half-Space Coverings

This module formalizes Lemmas 3.4–3.6 of Section 3.2 of Remie Janssen and Leonie van Steijn,
"Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets" (`arXiv:2102.12815`):

- `exists_dist_eq_one_on_segment_of_mem_perpHalfSpace` (`\label{lem:radiusToHalfSpace}`):
  every point `Q ∈ perpHalfSpace C P ∩ closedBall C 1` (with `dist C P = 1`) lies at unit
  distance from some point `U ∈ segment ℝ C P`.
- `iUnion_perpHalfSpace_eq_univ` (`\label{lem:AllHalfSpacesCoverEverything}`):
  whenever `C ∈ convexHull ℝ X`, the closed perpendicular half-spaces `perpHalfSpace C P` for
  `P ∈ X` cover the entire ambient space `E`.
- `isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact`:
  for any nonempty compact set `X` with minimal enclosing ball `(C, r)`, `C` lies in
  `convexHull ℝ (sphere C r ∩ X)`.
- `wellCenteredSimplex_connected` (`\label{lem:WellCenteredSimplex}`):
  every well-centered simplex of dimension `k ≥ 2` and minimal enclosing ball radius `1` has a
  connected induced unit-distance subgraph.

## Main declarations

- `Papers.«arxiv-2102.12815».exists_dist_eq_one_on_segment_of_mem_perpHalfSpace`
- `Papers.«arxiv-2102.12815».iUnion_perpHalfSpace_eq_univ`
- `Papers.«arxiv-2102.12815».isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact`
- `Papers.«arxiv-2102.12815».simplex_sphere_inter_subset_convexHull`
- `Papers.«arxiv-2102.12815».simplex_iUnion_perpHalfSpace_eq_univ`
- `Papers.«arxiv-2102.12815».wellCenteredSimplex_connected`

## Source correspondence

- `\label{lem:radiusToHalfSpace}`: `exists_dist_eq_one_on_segment_of_mem_perpHalfSpace`.
- `\label{lem:AllHalfSpacesCoverEverything}`: `iUnion_perpHalfSpace_eq_univ`,
  `simplex_iUnion_perpHalfSpace_eq_univ`.
- `\label{lem:WellCenteredSimplex}`: `wellCenteredSimplex_connected`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set SimpleGraph
open scoped Pointwise RealInnerProductSpace Topology

/-! ### Half-space distance bridge and half-space coverings -/

/-- **Lemma 3.4 (`\label{lem:radiusToHalfSpace}`)**: if `dist C P = 1` and
`Q ∈ perpHalfSpace C P ∩ closedBall C 1`, then there exists `U ∈ segment ℝ C P` with
`dist Q U = 1`. -/
theorem exists_dist_eq_one_on_segment_of_mem_perpHalfSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C P Q : E}
    (hCP : dist C P = 1) (hQ_half : Q ∈ perpHalfSpace C P) (hQ_ball : Q ∈ closedBall C 1) :
    ∃ U ∈ segment ℝ C P, dist Q U = 1 := by
  have hdQC : dist Q C ≤ 1 := mem_closedBall.1 hQ_ball
  have hdQP : 1 ≤ dist Q P := by
    rw [_root_.dist_comm]
    exact one_le_dist_of_mem_perpHalfSpace hCP hQ_half
  let γ : ℝ → E := fun t ↦ (1 - t) • C + t • P
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : dist Q (γ 0) ≤ 1 := by simpa [γ] using hdQC
  have hγ1 : 1 ≤ dist Q (γ 1) := by simpa [γ] using hdQP
  obtain ⟨t, ht_mem, ht_dist⟩ :=
    intermediate_value_Icc zero_le_one (continuous_const.dist hγ_cont).continuousOn ⟨hγ0, hγ1⟩
  refine ⟨γ t, ⟨1 - t, t, sub_nonneg.2 ht_mem.2, ht_mem.1, sub_add_cancel 1 t, rfl⟩, ht_dist⟩

/-- **Lemma 3.5 (`\label{lem:AllHalfSpacesCoverEverything}`)**: whenever `C ∈ convexHull ℝ X`,
the closed half-spaces `perpHalfSpace C P` (`P ∈ X`) cover the entire ambient space `E`. -/
theorem iUnion_perpHalfSpace_eq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {C : E} (hC : C ∈ convexHull ℝ X) :
    (⋃ P ∈ X, perpHalfSpace C P) = univ := by
  ext Q
  simp only [mem_iUnion, exists_prop, mem_univ, iff_true]
  by_contra hnot
  push Not at hnot
  let Hpos : Set E := {P : E | 0 < ⟪P - C, Q - C⟫}
  have hX_sub : X ⊆ Hpos := fun P hP ↦ by
    change 0 < ⟪P - C, Q - C⟫
    exact not_le.1 (by simpa [mem_perpHalfSpace] using hnot P hP)
  have hHpos_conv : Convex ℝ Hpos := by
    intro P₁ hP₁ P₂ hP₂ a b ha hb hab
    change 0 < ⟪(a • P₁ + b • P₂) - C, Q - C⟫
    have hsplit : (a • P₁ + b • P₂) - C = a • (P₁ - C) + b • (P₂ - C) := by
      calc (a • P₁ + b • P₂) - C = (a • P₁ + b • P₂) - (a + b) • C := by rw [hab, one_smul]
        _ = a • (P₁ - C) + b • (P₂ - C) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsplit, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real]
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      change 0 < ⟪P₂ - C, Q - C⟫ at hP₂
      rw [hb1]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hP₁) (mul_nonneg hb (le_of_lt hP₂))
  have hC_mem : C ∈ Hpos := convexHull_min hX_sub hHpos_conv hC
  change 0 < ⟪C - C, Q - C⟫ at hC_mem
  simp at hC_mem

/-- For any nonempty compact subset `X` of a finite-dimensional real inner product space with
minimal enclosing ball `(C, r)`, the center `C` lies in `convexHull ℝ (sphere C r ∩ X)`. -/
theorem isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Set E} (hX_ne : X.Nonempty)
    (hX_comp : IsCompact X) {C : E} {r : ℝ} (hmeb : IsMinimalEnclosingBall X C r) :
    C ∈ convexHull ℝ (sphere C r ∩ X) := by
  by_contra hC_not
  have hr_pos : 0 < r := by
    rcases hmeb.1.1.eq_or_lt with hr0 | hpos
    · cases hr0
      obtain ⟨x₀, hx₀⟩ := hX_ne
      have hx₀_eq : x₀ = C := by
        have hd := hmeb.1.dist_le hx₀
        have hd0 : dist C x₀ = 0 := le_antisymm hd dist_nonneg
        exact (dist_eq_zero.1 hd0).symm
      exact False.elim (hC_not
        (subset_convexHull ℝ _ ⟨mem_sphere.2 (_root_.dist_self C), hx₀_eq ▸ hx₀⟩))
    · exact hpos
  rcases (sphere C r ∩ X).eq_empty_or_nonempty with hemp | hS_ne
  · obtain ⟨x₀, hx₀, hmax⟩ :=
      hX_comp.exists_isMaxOn hX_ne (continuous_const.dist continuous_id).continuousOn
    have hx₀_not_sph : x₀ ∉ sphere C r := fun hsph ↦ by
      have : x₀ ∈ (∅ : Set E) := hemp ▸ ⟨hsph, hx₀⟩
      exact this
    have hx₀_lt : dist C x₀ < r := by
      refine lt_of_le_of_ne (hmeb.1.dist_le hx₀) fun heq ↦ hx₀_not_sph ?_
      rw [mem_sphere, _root_.dist_comm]
      exact heq
    have henc₀ : IsEnclosingBall X C (dist C x₀) :=
      ⟨dist_nonneg, fun x hx ↦ mem_closedBall'.2 (hmax hx)⟩
    linarith [hmeb.2 C (dist C x₀) henc₀]
  · let K₀ := convexHull ℝ (sphere C r ∩ X)
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    have hK₀_comp : IsCompact K₀ := (hX_comp.inter_left isClosed_sphere).convexHull
    have hK₀_ne : K₀.Nonempty := hS_ne.convexHull
    obtain ⟨P₀, hP₀, hmin⟩ :=
      hK₀_comp.exists_isMinOn hK₀_ne (continuous_const.dist continuous_id).continuousOn
    have hP₀_ne : P₀ ≠ C := fun h ↦ by
      cases h
      exact hC_not hP₀
    let v := P₀ - C
    have hv_ne : v ≠ 0 := sub_ne_zero.2 hP₀_ne
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    have hv_le_r : ‖v‖ ≤ r := by
      have hK₀_ball : K₀ ⊆ closedBall C r :=
        convexHull_min (inter_subset_left.trans sphere_subset_closedBall) (convex_closedBall C r)
      have hP₀_ball := mem_closedBall'.1 (hK₀_ball hP₀)
      rwa [_root_.dist_comm, dist_eq_norm] at hP₀_ball
    have hinner_ge : ∀ y ∈ K₀, ‖v‖ ^ 2 ≤ ⟪v, y - C⟫ := by
      intro y hy
      have hinner_nonneg : 0 ≤ ⟪v, y - P₀⟫ := by
        by_contra hlt
        push Not at hlt
        let t := min (1 : ℝ) (-⟪v, y - P₀⟫ / (‖y - P₀‖ ^ 2 + 1))
        have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.2 hlt) (by positivity))
        have ht_le1 : t ≤ 1 := min_le_left _ _
        have ht_bound : t * (‖y - P₀‖ ^ 2 + 1) ≤ -⟪v, y - P₀⟫ :=
          (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        have hcomb_mem : (1 - t) • P₀ + t • y ∈ K₀ :=
          (convex_convexHull ℝ _) hP₀ hy (sub_nonneg.2 ht_le1) ht_pos.le (sub_add_cancel 1 t)
        have hle : dist C P₀ ≤ dist C ((1 - t) • P₀ + t • y) := hmin hcomb_mem
        have hsq_le : dist C P₀ ^ 2 ≤ dist C ((1 - t) • P₀ + t • y) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hle 2
        have hsplit : ((1 - t) • P₀ + t • y) - C = v + t • (y - P₀) := by
          dsimp [v]; module
        rw [_root_.dist_comm C P₀, _root_.dist_comm C _, dist_eq_norm, dist_eq_norm, hsplit,
          @norm_add_sq_real E] at hsq_le
        change ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 + 2 * ⟪v, t • (y - P₀)⟫ + ‖t • (y - P₀)‖ ^ 2 at hsq_le
        rw [inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hsq_le
        nlinarith [sq_nonneg (‖y - P₀‖)]
      have hsplit : y - C = v + (y - P₀) := by dsimp [v]; abel
      rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq]
      linarith
    let δ := ‖v‖ ^ 2 / 2
    have hδ_pos : 0 < δ := half_pos (sq_pos_of_pos hv_norm)
    let U : Set E := {x : E | δ < ⟪v, x - C⟫}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (continuous_const.inner (continuous_id.sub continuous_const))
    have hsph_U : sphere C r ∩ X ⊆ U := fun x hx ↦ by
      have h1 := hinner_ge x (subset_convexHull ℝ _ hx)
      change δ < ⟪v, x - C⟫
      dsimp [δ]
      linarith [sq_pos_of_pos hv_norm]
    let X' := X \ U
    have hX'_comp : IsCompact X' := hX_comp.diff hU_open
    have hex_r₁ : ∃ r₁ < r, 0 ≤ r₁ ∧ ∀ x ∈ X', dist C x ≤ r₁ := by
      rcases X'.eq_empty_or_nonempty with hemp' | hX'_ne
      · exact ⟨0, hr_pos, le_rfl, fun x hx ↦ by simp [hemp'] at hx⟩
      · obtain ⟨x₁, hx₁, hmax'⟩ :=
          hX'_comp.exists_isMaxOn hX'_ne (continuous_const.dist continuous_id).continuousOn
        have hx₁_not_sph : x₁ ∉ sphere C r := fun hsph ↦ hx₁.2 (hsph_U ⟨hsph, hx₁.1⟩)
        have hx₁_lt : dist C x₁ < r := by
          refine lt_of_le_of_ne (hmeb.1.dist_le hx₁.1) fun heq ↦ hx₁_not_sph ?_
          rw [mem_sphere, _root_.dist_comm]
          exact heq
        exact ⟨dist C x₁, hx₁_lt, dist_nonneg, fun x hx ↦ hmax' hx⟩
    obtain ⟨r₁, hr₁_lt, hr₁_nonneg, hr₁_bound⟩ := hex_r₁
    let t := min (1 : ℝ) (min ((r - r₁) / (2 * ‖v‖)) (δ / ‖v‖ ^ 2))
    have ht_pos : 0 < t :=
      lt_min zero_lt_one
        (lt_min (div_pos (sub_pos.2 hr₁_lt) (mul_pos zero_lt_two hv_norm))
          (div_pos hδ_pos (sq_pos_of_pos hv_norm)))
    have ht_r₁ : t * ‖v‖ ≤ (r - r₁) / 2 := by
      have h1 : t ≤ (r - r₁) / (2 * ‖v‖) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : t * (2 * ‖v‖) ≤ r - r₁ := (le_div_iff₀ (mul_pos zero_lt_two hv_norm)).1 h1
      linarith
    have ht_δ : t * ‖v‖ ^ 2 ≤ δ := by
      have h1 : t ≤ δ / ‖v‖ ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact (le_div_iff₀ (sq_pos_of_pos hv_norm)).1 h1
    have hrad_diff_nonneg : 0 ≤ r ^ 2 - t * δ := by
      have h1 : t ≤ 1 := min_le_left _ _
      have hv_sq_le : ‖v‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_le_r 2
      dsimp [δ]
      nlinarith [sq_pos_of_pos hv_norm]
    let s := max ((r + r₁) / 2) (Real.sqrt (r ^ 2 - t * δ))
    have hs_nonneg : 0 ≤ s := le_max_of_le_left (by linarith)
    have hs_lt : s < r := by
      refine max_lt (by linarith) ?_
      rw [Real.sqrt_lt' hr_pos]
      nlinarith
    have henc_s : IsEnclosingBall X (C + t • v) s := by
      refine ⟨hs_nonneg, fun x hx ↦ mem_closedBall'.2 ?_⟩
      by_cases hxU : x ∈ U
      · refine le_trans ?_ (le_max_right _ _)
        rw [Real.le_sqrt dist_nonneg hrad_diff_nonneg]
        have hsplit : x - (C + t • v) = (x - C) - t • v := by abel
        have hinner_comm : ⟪x - C, v⟫ = ⟪v, x - C⟫ := (real_inner_comm (x - C) v).symm
        rw [_root_.dist_comm, dist_eq_norm, hsplit, @norm_sub_sq_real E]
        rw [inner_smul_right, hinner_comm, norm_smul,
          Real.norm_of_nonneg ht_pos.le, mul_pow, ← dist_eq_norm, _root_.dist_comm x C]
        have hdx : dist C x ^ 2 ≤ r ^ 2 :=
          pow_le_pow_left₀ dist_nonneg (hmeb.1.dist_le hx) 2
        change dist C x ^ 2 - 2 * (t * ⟪v, x - C⟫) + t ^ 2 * ‖v‖ ^ 2 ≤ r ^ 2 - t * δ
        have hUx : δ < ⟪v, x - C⟫ := hxU
        nlinarith [sq_nonneg t]
      · refine le_trans ?_ (le_max_left _ _)
        have hd1 : dist (C + t • v) x ≤ dist (C + t • v) C + dist C x :=
          dist_triangle (C + t • v) C x
        have hd2 : dist (C + t • v) C = t * ‖v‖ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hd3 : dist C x ≤ r₁ := hr₁_bound x ⟨hx, hxU⟩
        linarith
    linarith [hmeb.2 (C + t • v) s henc_s]

theorem simplex_sphere_inter_subset_convexHull {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (S : Affine.Simplex ℝ E k) {C : E} {r : ℝ}
    (henc : IsEnclosingBall S.closedInterior C r) :
    sphere C r ∩ S.closedInterior ⊆
      convexHull ℝ (S.points '' {i : Fin (k + 1) | dist C (S.points i) = r}) := by
  rintro x ⟨hx_sph, hx_mem⟩
  obtain ⟨u, hu1, rfl⟩ :=
    eq_affineCombination_of_mem_affineSpan_of_fintype (S.closedInterior_subset_affineSpan hx_mem)
  have hu_Icc : ∀ j, u j ∈ Icc 0 1 := (S.affineCombination_mem_closedInterior_iff hu1).1 hx_mem
  have hu_zero : ∀ j, dist C (S.points j) ≠ r → u j = 0 := by
    intro j hj_ne
    by_contra huj_ne
    have huj_pos : 0 < u j := lt_of_le_of_ne (hu_Icc j).1 (Ne.symm huj_ne)
    have hlt : dist C (S.points j) < r :=
      lt_of_le_of_ne (henc.dist_le (S.point_mem_closedInterior j)) hj_ne
    have hsub_comb :
        C - Finset.univ.affineCombination ℝ S.points u = ∑ i, u i • (C - S.points i) := by
      rw [Finset.affineCombination_eq_linear_combination Finset.univ S.points u hu1]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hu1, one_smul]
    have hnorm_le :
        dist C (Finset.univ.affineCombination ℝ S.points u) ≤ ∑ i, u i * dist C (S.points i) := by
      rw [dist_eq_norm, hsub_comb]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hu_Icc i).1, ← dist_eq_norm]
    have hsum_lt : ∑ i, u i * dist C (S.points i) < r := by
      have hsum_r : ∑ i : Fin (k + 1), u i * r = r := by
        rw [← Finset.sum_mul, hu1, one_mul]
      rw [← hsum_r]
      refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
        (henc.dist_le (S.point_mem_closedInterior i)) (hu_Icc i).1)
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hlt huj_pos⟩
    have hdist_r : dist C (Finset.univ.affineCombination ℝ S.points u) = r := by
      rw [_root_.dist_comm]
      exact mem_sphere.1 hx_sph
    linarith
  rw [Finset.affineCombination_eq_linear_combination Finset.univ S.points u hu1]
  let I : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ u i ≠ 0
  have hsum_eq : ∑ i : Fin (k + 1), u i • S.points i = ∑ i ∈ I, u i • S.points i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ ?_
    have hui0 : u i = 0 := by simpa [I] using hi
    simp [hui0]
  have hsum_I : ∑ i ∈ I, u i = 1 := by
    rw [← hu1]
    refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ ?_
    simpa [I] using hi
  rw [hsum_eq]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hu_Icc i).1) hsum_I fun i hi ↦ ?_
  refine subset_convexHull ℝ _ ⟨i, ?_, rfl⟩
  by_contra hne
  have hui0 : u i = 0 := hu_zero i hne
  simp [I, hui0] at hi

/-- **Lemma 3.5 (`\label{lem:AllHalfSpacesCoverEverything}`, simplex specialization)**:
for a simplex `S` with minimal enclosing ball `(C, r)`, the half-spaces `perpHalfSpace C P`
for sphere-contact vertices `P` of `S` cover `E`. -/
theorem simplex_iUnion_perpHalfSpace_eq_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (S : Affine.Simplex ℝ E k)
    {C : E} {r : ℝ} (hmeb : IsMinimalEnclosingBall S.closedInterior C r) :
    (⋃ P ∈ S.points '' {i : Fin (k + 1) | dist C (S.points i) = r}, perpHalfSpace C P) = univ := by
  have hC_sph := isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact
    S.nonempty_closedInterior S.isCompact_closedInterior hmeb
  have hC_vert : C ∈ convexHull ℝ (S.points '' {i : Fin (k + 1) | dist C (S.points i) = r}) :=
    convexHull_min (simplex_sphere_inter_subset_convexHull S hmeb.1) (convex_convexHull ℝ _) hC_sph
  exact iUnion_perpHalfSpace_eq_univ hC_vert

/-! ### Well-centered simplices (`lem:WellCenteredSimplex`) -/

private lemma wellCenteredSimplex_segment_dist_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 2 ≤ k) (S : Affine.Simplex ℝ E k) {C : E}
    (hc_int : C ∈ S.interior) (hmeb : IsMinimalEnclosingBall S.closedInterior C 1)
    (i₀ : Fin (k + 1)) :
    ∃ B : ℕ, ∀ z ∈ segment ℝ C (S.points i₀),
      ∃ hz : z ∈ S.closedInterior,
        ((unitDistGraph E).induce S.closedInterior).Reachable
          ⟨C, S.interior_subset_closedInterior hc_int⟩ ⟨z, hz⟩ ∧
        ((unitDistGraph E).induce S.closedInterior).dist
          ⟨C, S.interior_subset_closedInterior hc_int⟩ ⟨z, hz⟩ ≤ B := by
  let P := S.points i₀
  have hdCP : dist C P = 1 :=
    dist_points_eq_of_isMinimalEnclosingBall_of_mem_interior S hmeb hc_int i₀
  have hC_conv : C ∈ convexHull ℝ (range S.points) := by
    rw [S.convexHull_eq_closedInterior]
    exact S.interior_subset_closedInterior hc_int
  have hcov := iUnion_perpHalfSpace_eq_univ hC_conv
  have hP_cov : P ∈ ⋃ Q ∈ range S.points, perpHalfSpace C Q := by
    rw [hcov]; exact mem_univ P
  simp only [mem_iUnion, mem_range, exists_prop, exists_exists_eq_and] at hP_cov
  obtain ⟨i₁, hP_half⟩ := hP_cov
  let Q := S.points i₁
  have hdCQ : dist C Q = 1 :=
    dist_points_eq_of_isMinimalEnclosingBall_of_mem_interior S hmeb hc_int i₁
  have hi₀₁ : i₀ ≠ i₁ := by
    rintro rfl
    rw [mem_perpHalfSpace, real_inner_self_eq_norm_sq, ← dist_eq_norm, _root_.dist_comm, hdCP]
      at hP_half
    norm_num at hP_half
  have hdQP_ge_sqrt2 : Real.sqrt 2 ≤ dist Q P := by
    rw [Real.sqrt_le_left dist_nonneg]
    have hsq := dist_sq_add_dist_sq_le_of_mem_perpHalfSpace (C := C) (P := Q) (x := P) hP_half
    rw [hdCQ, hdCP] at hsq
    linarith
  have hdQP_gt_one : 1 < dist Q P := by
    have h1lt : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    exact h1lt.trans_le hdQP_ge_sqrt2
  let x := dist Q P - 1
  have hx0 : 0 < x := sub_pos.2 hdQP_gt_one
  obtain ⟨w, hw1, hC_comb⟩ :=
    eq_affineCombination_of_mem_affineSpan_of_fintype
      (S.closedInterior_subset_affineSpan (S.interior_subset_closedInterior hc_int))
  have hw_pos : ∀ j, w j ∈ Ioo 0 1 :=
    (S.affineCombination_mem_interior_iff hw1).1 (hC_comb ▸ hc_int)
  let Irem : Finset (Fin (k + 1)) := Finset.univ \ {i₀, i₁}
  have hIrem_ne : Irem.Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    have hsub_le : ({i₀, i₁} : Finset (Fin (k + 1))).card ≤ 2 := Finset.card_le_two
    have huniv_card : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by simp
    omega
  obtain ⟨j₀, hj₀⟩ := hIrem_ne
  let s_rem := ∑ j ∈ Irem, w j
  have hs_rem_pos : 0 < s_rem :=
    Finset.sum_pos (fun j _ ↦ (hw_pos j).1) ⟨j₀, hj₀⟩
  have hw_split : w i₀ + w i₁ + s_rem = 1 := by
    rw [← hw1]
    have hunion : ({i₀, i₁} : Finset (Fin (k + 1))) ∪ Irem = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hdisj : Disjoint ({i₀, i₁} : Finset (Fin (k + 1))) Irem := Finset.disjoint_sdiff
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hi₀₁, add_assoc]
  let R : E := ∑ j ∈ Irem, (w j / s_rem) • S.points j
  have hR_mem : R ∈ S.closedInterior := by
    rw [← S.convexHull_eq_closedInterior]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ div_nonneg (hw_pos j).1.le hs_rem_pos.le)
      ?_ (fun j _ ↦ subset_convexHull ℝ _ (mem_range_self j))
    rw [← Finset.sum_div, div_self hs_rem_pos.ne']
  have hQPR_aff : AffineIndependent ℝ ![Q, P, R] := by
    rw [affineIndependent_iff]
    intro s c hc_sum hc_comb
    have hc_univ_sum : ∑ m : Fin 3, (if m ∈ s then c m else 0) = 0 := by
      have hfilt : Finset.univ.filter (fun m ↦ m ∈ s) = s := by ext m; simp
      rw [← Finset.sum_filter, hfilt]
      exact hc_sum
    have hc_univ_comb :
        ∑ m : Fin 3, (if m ∈ s then c m else 0) • (![Q, P, R] m) = 0 := by
      have hfilt : Finset.univ.filter (fun m ↦ m ∈ s) = s := by ext m; simp
      simp_rw [ite_smul, zero_smul]
      rw [← Finset.sum_filter, hfilt]
      exact hc_comb
    let c₀ := if (0 : Fin 3) ∈ s then c 0 else 0
    let c₁ := if (1 : Fin 3) ∈ s then c 1 else 0
    let c₂ := if (2 : Fin 3) ∈ s then c 2 else 0
    let c' : Fin (k + 1) → ℝ := fun j ↦
      if j = i₁ then c₀ else if j = i₀ then c₁ else c₂ * (w j / s_rem)
    have hc'_sum : ∑ j : Fin (k + 1), c' j = 0 := by
      have hunion : ({i₀, i₁} : Finset (Fin (k + 1))) ∪ Irem = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hdisj : Disjoint ({i₀, i₁} : Finset (Fin (k + 1))) Irem := Finset.disjoint_sdiff
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hi₀₁]
      have hc'0 : c' i₀ = c₁ := by simp [c', hi₀₁]
      have hc'1 : c' i₁ = c₀ := by simp [c']
      have hc'_rem : ∑ j ∈ Irem, c' j = c₂ := by
        have hcongr : ∑ j ∈ Irem, c' j = ∑ j ∈ Irem, c₂ * (w j / s_rem) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Irem, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at hj
          simp [c', hj.1, hj.2]
        rw [hcongr, ← Finset.mul_sum, ← Finset.sum_div, div_self hs_rem_pos.ne', mul_one]
      rw [hc'0, hc'1, hc'_rem]
      simp only [Fin.sum_univ_three] at hc_univ_sum
      linarith
    have hc'_comb : ∑ j : Fin (k + 1), c' j • S.points j = 0 := by
      have hunion : ({i₀, i₁} : Finset (Fin (k + 1))) ∪ Irem = Finset.univ :=
        Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hdisj : Disjoint ({i₀, i₁} : Finset (Fin (k + 1))) Irem := Finset.disjoint_sdiff
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hi₀₁]
      have hc'0 : c' i₀ • S.points i₀ = c₁ • P := by simp [c', hi₀₁, P]
      have hc'1 : c' i₁ • S.points i₁ = c₀ • Q := by simp [c', Q]
      have hc'_rem : ∑ j ∈ Irem, c' j • S.points j = c₂ • R := by
        have hcongr : ∑ j ∈ Irem, c' j • S.points j =
            ∑ j ∈ Irem, (c₂ * (w j / s_rem)) • S.points j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Irem, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at hj
          simp [c', hj.1, hj.2]
        rw [hcongr]
        simp_rw [mul_smul]
        rw [← Finset.smul_sum]
      rw [hc'0, hc'1, hc'_rem]
      simp only [Fin.sum_univ_three] at hc_univ_comb
      calc c₁ • P + c₀ • Q + c₂ • R = c₀ • Q + c₁ • P + c₂ • R := by abel
        _ = 0 := hc_univ_comb
    have hc'_zero := affineIndependent_iff.1 S.independent Finset.univ c' hc'_sum hc'_comb
    have hc2 : c₂ = 0 := by
      have hval := hc'_zero j₀ (Finset.mem_univ j₀)
      simp only [Irem, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, not_or] at hj₀
      simp only [c', hj₀.1, hj₀.2, ↓reduceIte, mul_eq_zero, div_eq_zero_iff] at hval
      rcases hval with h | h | h
      · exact h
      · linarith [(hw_pos j₀).1]
      · linarith
    have hc0 : c₀ = 0 := by
      have hval := hc'_zero i₁ (Finset.mem_univ i₁)
      simpa [c'] using hval
    have hc1 : c₁ = 0 := by
      have hval := hc'_zero i₀ (Finset.mem_univ i₀)
      simpa [c', hi₀₁] using hval
    intro m hm
    fin_cases m <;> simp_all [c₀, c₁, c₂]
  let T : Affine.Simplex ℝ E 2 := ⟨![Q, P, R], hQPR_aff⟩
  have hT_sub : T.closedInterior ⊆ S.closedInterior := by
    rw [← T.convexHull_eq_closedInterior, ← S.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro y ⟨m, rfl⟩
    fin_cases m
    · exact subset_convexHull ℝ _ (mem_range_self i₁)
    · exact subset_convexHull ℝ _ (mem_range_self i₀)
    · exact S.convexHull_eq_closedInterior ▸ hR_mem
  have hC_T_int : C ∈ T.interior := by
    have hsumT : ∑ m : Fin 3, (![w i₁, w i₀, s_rem] : Fin 3 → ℝ) m = 1 := by
      simp [Fin.sum_univ_three]
      linarith
    have hcombT : Finset.univ.affineCombination ℝ T.points ![w i₁, w i₀, s_rem] = C := by
      rw [Finset.affineCombination_eq_linear_combination Finset.univ T.points _ hsumT,
        Fin.sum_univ_three]
      have hC_lin : C = w i₀ • P + w i₁ • Q + s_rem • R := by
        rw [hC_comb, Finset.affineCombination_eq_linear_combination Finset.univ S.points w hw1]
        have hunion : ({i₀, i₁} : Finset (Fin (k + 1))) ∪ Irem = Finset.univ :=
          Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have hdisj : Disjoint ({i₀, i₁} : Finset (Fin (k + 1))) Irem := Finset.disjoint_sdiff
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hi₀₁]
        have hsR : s_rem • R = ∑ j ∈ Irem, w j • S.points j := by
          dsimp [R]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ hs_rem_pos.ne']
        rw [hsR, add_assoc]
      rw [hC_lin]
      simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one]
      abel
    rw [← hcombT, T.affineCombination_mem_interior_iff hsumT]
    intro m
    fin_cases m
    · change w i₁ ∈ Ioo 0 1
      exact ⟨(hw_pos i₁).1, by linarith [(hw_pos i₀).1, hs_rem_pos, hw_split]⟩
    · change w i₀ ∈ Ioo 0 1
      exact ⟨(hw_pos i₀).1, by linarith [(hw_pos i₁).1, hs_rem_pos, hw_split]⟩
    · change s_rem ∈ Ioo 0 1
      exact ⟨hs_rem_pos, by linarith [(hw_pos i₀).1, (hw_pos i₁).1, hw_split]⟩
  obtain ⟨B_wig, hwig_all⟩ := triangleWiggle_reachable_and_dist_le T (i₀ := 0) (i₁ := 1)
    (by decide) hx0
    (by simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one]; dsimp [x]; ring) hC_T_int
    (by simp only [T, Matrix.cons_val_zero, _root_.dist_comm]; exact hdCQ)
    (by simp only [T, Matrix.cons_val_one, Matrix.cons_val_zero, _root_.dist_comm]; exact hdCP)
  let γ_QP : ℝ → E := fun t ↦ (1 - t) • Q + t • P
  have hγ_QP_cont : Continuous γ_QP := by fun_prop
  have hγ_QP_mem : ∀ t ∈ Icc 0 1, γ_QP t ∈ T.closedInterior := by
    intro t ht
    rw [← T.convexHull_eq_closedInterior]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self (0 : Fin 3)))
      (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3)))
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  let GS := (unitDistGraph E).induce S.closedInterior
  have hγ_QP_reach : ∀ (t : ℝ) (ht : t ∈ Icc 0 (x / (1 + x))),
      GS.Reachable
        ⟨C, S.interior_subset_closedInterior hc_int⟩
        ⟨γ_QP t, hT_sub (hγ_QP_mem t
          ⟨ht.1, ht.2.trans ((div_le_one (by linarith)).2 (by linarith))⟩)⟩ ∧
      GS.dist
        ⟨C, S.interior_subset_closedInterior hc_int⟩
        ⟨γ_QP t, hT_sub (hγ_QP_mem t
          ⟨ht.1, ht.2.trans ((div_le_one (by linarith)).2 (by linarith))⟩)⟩ ≤ 1 + B_wig := by
    intro t ht
    have ht_le1 : t ≤ 1 := ht.2.trans ((div_le_one (by linarith)).2 (by linarith))
    have hγ0_eq : γ_QP 0 = Q := by simp [γ_QP]
    have hseg0 : γ_QP 0 ∈ segment ℝ (T.points 0) (T.points 1) := by
      rw [hγ0_eq]; exact left_mem_segment ℝ _ _
    have hball0 : γ_QP 0 ∈ closedBall (T.points 0) x := by
      rw [mem_closedBall, hγ0_eq]; simp only [T, Matrix.cons_val_zero, _root_.dist_self]
      exact hx0.le
    have hseg_mem : γ_QP t ∈ segment ℝ (T.points 0) (T.points 1) :=
      ⟨1 - t, t, sub_nonneg.2 ht_le1, ht.1, sub_add_cancel 1 t, rfl⟩
    have hball_mem : γ_QP t ∈ closedBall (T.points 0) x := by
      rw [mem_closedBall, _root_.dist_comm]
      change dist Q ((1 - t) • Q + t • P) ≤ x
      have hsub : ((1 - t) • Q + t • P) - Q = t • (P - Q) := by module
      rw [_root_.dist_comm Q _, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht.1,
        ← dist_eq_norm, _root_.dist_comm P Q]
      have hQP_eq : dist Q P = 1 + x := by dsimp [x]; ring
      rw [hQP_eq]
      calc t * (1 + x) ≤ (x / (1 + x)) * (1 + x) :=
            mul_le_mul_of_nonneg_right ht.2 (by linarith)
        _ = x := div_mul_cancel₀ x (by linarith)
    obtain ⟨hwig, hwig_d⟩ := hwig_all
      (u := ⟨γ_QP 0, hγ_QP_mem 0 ⟨le_rfl, zero_le_one⟩⟩) hseg0 hball0
      (v := ⟨γ_QP t, hγ_QP_mem t ⟨ht.1, ht_le1⟩⟩) hseg_mem hball_mem
    have hadjC0 : GS.Adj
        ⟨C, S.interior_subset_closedInterior hc_int⟩
        ⟨γ_QP 0, hT_sub (hγ_QP_mem 0 ⟨le_rfl, zero_le_one⟩)⟩ := by
      change dist C (γ_QP 0) = 1
      rw [hγ0_eq]; exact hdCQ
    have hpush := unitDistInduce_reachable_of_isometry isometry_id hT_sub hwig
    have hpush_d := unitDistInduce_dist_le_of_isometry isometry_id hT_sub hwig
    have htri := (Adj.reachable hadjC0).dist_triangle_left
      ⟨γ_QP t, hT_sub (hγ_QP_mem t ⟨ht.1, ht_le1⟩)⟩
    rw [GS.dist_eq_one_iff_adj.2 hadjC0] at htri
    dsimp only [GS, id_eq] at hpush_d htri ⊢
    exact ⟨(Adj.reachable hadjC0).trans hpush, by omega⟩
  refine ⟨2 + B_wig, fun z hz ↦ ?_⟩
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have hcomb_mem : a • C + b • P ∈ S.closedInterior :=
    S.convexHull_eq_closedInterior ▸ (convex_convexHull ℝ _).segment_subset
      (S.convexHull_eq_closedInterior ▸ S.interior_subset_closedInterior hc_int)
      (S.convexHull_eq_closedInterior ▸ S.point_mem_closedInterior i₀)
      ⟨a, b, ha, hb, hab, rfl⟩
  let u := C - Q
  let v := P - C
  have hu_norm : ‖u‖ = 1 := by rw [← dist_eq_norm]; exact hdCQ
  have hv_norm : ‖v‖ = 1 := by rw [← dist_eq_norm, _root_.dist_comm]; exact hdCP
  have huv_sum : u + v = P - Q := by dsimp [u, v]; abel
  have huv_norm : ‖u + v‖ = 1 + x := by
    rw [huv_sum, ← dist_eq_norm, _root_.dist_comm]
    dsimp [x]; ring
  have huv_inner : 2 * ⟪u, v⟫ = (1 + x) ^ 2 - 2 := by
    have hsq := @norm_add_sq_real E _ _ u v
    rw [huv_norm, hu_norm, hv_norm] at hsq
    linarith
  have huv_nonneg : 0 ≤ ⟪u, v⟫ := by
    have h2 : (2 : ℝ) ≤ (1 + x) ^ 2 := by
      have hsq : Real.sqrt 2 ^ 2 ≤ (1 + x) ^ 2 := by
        refine pow_le_pow_left₀ (Real.sqrt_nonneg 2) ?_ 2
        dsimp [x]; linarith
      rwa [Real.sq_sqrt zero_le_two] at hsq
    linarith
  have hd_z0 : 1 ≤ dist (a • C + b • P) (γ_QP 0) := by
    have hγ0 : γ_QP 0 = Q := by simp [γ_QP]
    rw [hγ0, dist_eq_norm]
    rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow]
    have ha_eq : a = 1 - b := by linarith
    have hsplit : (a • C + b • P) - Q = u + b • v := by
      rw [ha_eq]; dsimp [u, v]; module
    rw [hsplit, @norm_add_sq_real E, hu_norm, norm_smul, Real.norm_of_nonneg hb, hv_norm,
      inner_smul_right]
    nlinarith
  let tX := x / (1 + x)
  have htX_pos : 0 < tX := div_pos hx0 (by linarith)
  have hd_ztX : dist (a • C + b • P) (γ_QP tX) ≤ 1 := by
    rw [dist_eq_norm]
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    have hsplit : (a • C + b • P) - γ_QP tX =
        (1 / (1 + x)) • u + (b - tX) • v := by
      have htX1 : 1 - tX = 1 / (1 + x) := by
        dsimp [tX]
        rw [one_sub_div (by linarith)]
        ring
      have ha_eq : a = 1 - b := by linarith
      dsimp [γ_QP]
      rw [htX1, ha_eq]
      generalize hα : 1 / (1 + x) = α
      generalize hβ : tX = β
      have hαβ : α + β = 1 := by rw [← hα, ← hβ, ← htX1]; ring
      change (1 - b) • C + b • P - (α • Q + β • P) = α • (C - Q) + (b - β) • (P - C)
      calc (1 - b) • C + b • P - (α • Q + β • P)
          = (1 - b - α) • C + α • (C - Q) + (b - β) • (P - C) + (b - β) • C := by module
        _ = α • (C - Q) + (b - β) • (P - C) := by
          have hzero : 1 - b - α + (b - β) = 0 := by linarith
          calc (1 - b - α) • C + α • (C - Q) + (b - β) • (P - C) + (b - β) • C
              = (1 - b - α + (b - β)) • C + (α • (C - Q) + (b - β) • (P - C)) := by module
            _ = 0 • C + (α • (C - Q) + (b - β) • (P - C)) := congrArg (· • C + _) hzero
            _ = α • (C - Q) + (b - β) • (P - C) := by rw [zero_smul, zero_add]
    rw [hsplit, @norm_add_sq_real E, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, hu_norm, hv_norm, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real]
    have hidentity :
        ((1 / (1 + x)) * 1) ^ 2 + 2 * ((1 / (1 + x)) * ((b - tX) * ⟪u, v⟫)) +
          (b - tX) ^ 2 * 1 ^ 2 - 1 = (b - 1) * (b + x) := by
      have hinner : ⟪u, v⟫ = ((1 + x) ^ 2 - 2) / 2 := by linarith
      rw [hinner]
      dsimp [tX]
      field_simp
      ring
    have hb_le1 : b ≤ 1 := by linarith
    have hnonpos : (b - 1) * (b + x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨t, ht_mem, ht_dist⟩ :=
    intermediate_value_Icc' htX_pos.le (continuous_const.dist hγ_QP_cont).continuousOn
      ⟨hd_ztX, hd_z0⟩
  have hadj : GS.Adj
      ⟨γ_QP t, hT_sub (hγ_QP_mem t
        ⟨ht_mem.1, ht_mem.2.trans ((div_le_one (by linarith)).2 (by linarith))⟩)⟩
      ⟨a • C + b • P, hcomb_mem⟩ := by
    change dist (γ_QP t) (a • C + b • P) = 1
    rwa [_root_.dist_comm]
  obtain ⟨hr, hd⟩ := hγ_QP_reach t ht_mem
  have htri := hr.dist_triangle_left ⟨a • C + b • P, hcomb_mem⟩
  rw [GS.dist_eq_one_iff_adj.2 hadj] at htri
  dsimp only [GS, P] at hd htri ⊢
  exact ⟨hcomb_mem, hr.trans (Adj.reachable hadj), by omega⟩

private lemma wellCenteredSimplex_connected_and_ediam_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 2 ≤ k) (S : Affine.Simplex ℝ E k) {C : E}
    (hwell : IsWellCenteredSimplex S) (hmeb : IsMinimalEnclosingBall S.closedInterior C 1) :
    ((unitDistGraph E).induce S.closedInterior).Connected ∧
      ((unitDistGraph E).induce S.closedInterior).ediam < ⊤ := by
  obtain ⟨c', r', hmeb', hc'⟩ := hwell
  have hC_eq_c' : C = c' := by
    let W : Submodule ℝ E := Submodule.span ℝ (insert C (insert c' (range S.points)))
    have hW_fin : FiniteDimensional ℝ W :=
      FiniteDimensional.span_of_finite ℝ (((finite_range S.points).insert c').insert C)
    have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    let CW : W := ⟨C, Submodule.subset_span (mem_insert C _)⟩
    let c'W : W := ⟨c', Submodule.subset_span (mem_insert_of_mem C (mem_insert c' _))⟩
    let ptsW : Fin (k + 1) → W := fun j ↦
      ⟨S.points j, Submodule.subset_span
        (mem_insert_of_mem C (mem_insert_of_mem c' (mem_range_self j)))⟩
    have hindW : AffineIndependent ℝ ptsW :=
      AffineIndependent.of_comp W.subtypeₗᵢ.toAffineIsometry.toAffineMap S.independent
    let SW : Affine.Simplex ℝ W k := ⟨ptsW, hindW⟩
    have hSW_closed : W.subtype '' SW.closedInterior = S.closedInterior := by
      have hmap : SW.map W.subtypeₗᵢ.toAffineIsometry.toAffineMap W.subtype_injective = S := by
        ext j; rfl
      rw [← hmap, SW.closedInterior_map (f := W.subtypeₗᵢ.toAffineIsometry.toAffineMap)
        W.subtype_injective]
      rfl
    have hmebW : IsMinimalEnclosingBall SW.closedInterior CW 1 := by
      refine ⟨⟨zero_le_one, fun x hx ↦ mem_closedBall'.2 ?_⟩,
        fun w s hws ↦ hmeb.2 (w : E) s ⟨hws.1, ?_⟩⟩
      · rw [Subtype.dist_eq]
        exact hmeb.1.dist_le (hSW_closed ▸ mem_image_of_mem _ hx)
      · rw [← hSW_closed]
        rintro _ ⟨x, hx, rfl⟩
        exact mem_closedBall'.2
          (by change dist (w : E) (x : E) ≤ s; rw [← Subtype.dist_eq]; exact hws.dist_le hx)
    have hmeb'W : IsMinimalEnclosingBall SW.closedInterior c'W r' := by
      refine ⟨⟨hmeb'.1.1, fun x hx ↦ mem_closedBall'.2 ?_⟩,
        fun w s hws ↦ hmeb'.2 (w : E) s ⟨hws.1, ?_⟩⟩
      · rw [Subtype.dist_eq]
        exact hmeb'.1.dist_le (hSW_closed ▸ mem_image_of_mem _ hx)
      · rw [← hSW_closed]
        rintro _ ⟨x, hx, rfl⟩
        exact mem_closedBall'.2
          (by change dist (w : E) (x : E) ≤ s; rw [← Subtype.dist_eq]; exact hws.dist_le hx)
    exact congrArg Subtype.val (hmebW.unique SW.nonempty_closedInterior hmeb'W).1
  have hc_int : C ∈ S.interior := hC_eq_c' ▸ hc'
  have hC_mem : C ∈ S.closedInterior := S.interior_subset_closedInterior hc_int
  choose B_seg hB_seg using wellCenteredSimplex_segment_dist_bound hk S hc_int hmeb
  let B_max : ℕ := Finset.univ.sup B_seg
  let G := (unitDistGraph E).induce S.closedInterior
  have hall : ∀ u : S.closedInterior,
      G.Reachable ⟨C, hC_mem⟩ u ∧ G.dist ⟨C, hC_mem⟩ u ≤ B_max + 1 := by
    intro u
    have hC_conv : C ∈ convexHull ℝ (range S.points) := S.convexHull_eq_closedInterior ▸ hC_mem
    have hu_cov : u.1 ∈ ⋃ P ∈ range S.points, perpHalfSpace C P := by
      rw [iUnion_perpHalfSpace_eq_univ hC_conv]; exact mem_univ u.1
    simp only [mem_iUnion, mem_range, exists_prop, exists_exists_eq_and] at hu_cov
    obtain ⟨i₀, hu_half⟩ := hu_cov
    have hdCP : dist C (S.points i₀) = 1 :=
      dist_points_eq_of_isMinimalEnclosingBall_of_mem_interior S hmeb hc_int i₀
    obtain ⟨U, hU_seg, hdQU⟩ :=
      exists_dist_eq_one_on_segment_of_mem_perpHalfSpace hdCP hu_half (hmeb.1.2 u.2)
    obtain ⟨hU_mem, hrU, hdU⟩ := hB_seg i₀ U hU_seg
    have hadj : G.Adj ⟨U, hU_mem⟩ u := by
      change dist U u.1 = 1
      rwa [_root_.dist_comm]
    have htri := hrU.dist_triangle_left u
    rw [G.dist_eq_one_iff_adj.2 hadj] at htri
    have hle_sup : B_seg i₀ ≤ B_max := Finset.le_sup (Finset.mem_univ i₀)
    dsimp only [G] at hdU htri ⊢
    exact ⟨hrU.trans (Adj.reachable hadj), by omega⟩
  refine ⟨?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    exact ⟨⟨C, hC_mem⟩, fun u ↦ (hall u).1⟩
  · refine lt_of_le_of_lt (ediam_le_of_edist_le (k := 2 * (B_max + 1)) fun u v ↦ ?_)
      (ENat.natCast_lt_top _)
    have htri := (hall u).1.symm.dist_triangle_left v
    rw [G.dist_comm (u := u) (v := ⟨C, hC_mem⟩)] at htri
    have hu := (hall u).2
    have hv := (hall v).2
    rw [← ((hall u).1.symm.trans (hall v).1).coe_dist_eq_edist]
    exact_mod_cast (by omega : G.dist u v ≤ 2 * (B_max + 1))

/-- **Lemma 3.6 (`\label{lem:WellCenteredSimplex}`)**: every well-centered simplex `S` of
dimension `k ≥ 2` and minimal enclosing ball radius `1` has a connected induced unit-distance
subgraph. -/
theorem wellCenteredSimplex_connected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 2 ≤ k) (S : Affine.Simplex ℝ E k) {C : E}
    (hwell : IsWellCenteredSimplex S) (hmeb : IsMinimalEnclosingBall S.closedInterior C 1) :
    ((unitDistGraph E).induce S.closedInterior).Connected :=
  (wellCenteredSimplex_connected_and_ediam_lt_top hk S hwell hmeb).1

/-- Extended graph diameter finiteness for Lemma 3.6: every well-centered simplex `S` of
dimension `k ≥ 2` and minimal enclosing ball radius `1` has `ediam < ⊤`. -/
theorem wellCenteredSimplex_ediam_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 2 ≤ k) (S : Affine.Simplex ℝ E k) {C : E}
    (hwell : IsWellCenteredSimplex S) (hmeb : IsMinimalEnclosingBall S.closedInterior C 1) :
    ((unitDistGraph E).induce S.closedInterior).ediam < ⊤ :=
  (wellCenteredSimplex_connected_and_ediam_lt_top hk S hwell hmeb).2

end Papers.arxiv_2102_12815
