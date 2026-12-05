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

public import Papers.arxiv_2102_12815.Scaling

/-!
# Connectedness of Unit-Distance Subgraphs Induced by Closed Convex Sets

This module formalizes Theorem 4.3 (`\label{the:ConvexConnected}`) and Corollary 4.4
(`\label{cor:ConvexNonClosedConnected}`) of Remie Janssen and Leonie van Steijn,
"Connectedness of Unit Distance Subgraphs Induced by Closed Convex Sets" (`arXiv:2102.12815`),
building on Lemma 4.1 and Lemma 4.2 in `Papers.«arxiv-2102.12815».Scaling`:

1. **Theorem 4.3 (`\label{the:ConvexConnected}`)**:
   `isClosed_convex_connected_iff` (a nonempty closed convex subset `X` of a finite-dimensional
   real inner product space has connected induced unit-distance subgraph iff
   `enclosingERadius X = 0` or `1 ≤ enclosingERadius X ∧ ¬Collinear ℝ X`) and
   `isClosed_convex_ediam_lt_top` (for bounded closed convex `X`, the graph diameter is finite).
2. **Corollary 4.4 (`\label{cor:ConvexNonClosedConnected}`)**:
   `convex_connected_of_enclosingERadius_gt_one` (a not-necessarily-closed convex set `X` has
   connected induced unit-distance subgraph whenever `enclosingERadius X = 0` or
   `1 < enclosingERadius X ∧ ¬Collinear ℝ X`).

## Main declarations

- `Papers.«arxiv-2102.12815».isClosed_convex_connected_iff`
- `Papers.«arxiv-2102.12815».isClosed_convex_ediam_lt_top`
- `Papers.«arxiv-2102.12815».convex_connected_of_enclosingERadius_gt_one`

## Source correspondence

- Theorem 4.3 (`\label{the:ConvexConnected}`): `isClosed_convex_connected_iff`,
  `isClosed_convex_ediam_lt_top`.
- Corollary 4.4 (`\label{cor:ConvexNonClosedConnected}`):
  `convex_connected_of_enclosingERadius_gt_one`.

## Formalization notes

- Theorem 4.3 (`\label{the:ConvexConnected}`) requires `X` to be nonempty (in Mathlib,
  `SimpleGraph.Connected` includes `Nonempty V`, whereas `enclosingERadius ∅ = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2102_12815

open Metric Set SimpleGraph
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### Characterization for closed convex sets (`the:ConvexConnected`,
`cor:ConvexNonClosedConnected`) -/

private lemma collinear_affineSpan_pair {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p₀ p₁ : E) :
    Collinear ℝ (affineSpan ℝ ({p₀, p₁} : Set E) : Set E) := by
  have hp₀ : p₀ ∈ affineSpan ℝ ({p₀, p₁} : Set E) := subset_affineSpan ℝ _ (mem_insert p₀ _)
  have hp₁ : p₁ ∈ affineSpan ℝ ({p₀, p₁} : Set E) :=
    subset_affineSpan ℝ _ (mem_insert_of_mem _ (mem_singleton p₁))
  rw [collinear_iff_of_mem hp₀]
  refine ⟨p₁ - p₀, fun x hx ↦ ?_⟩
  have hdir : x -ᵥ p₀ ∈ (affineSpan ℝ ({p₀, p₁} : Set E)).direction :=
    AffineSubspace.vsub_mem_direction hx hp₀
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
  obtain ⟨t, ht⟩ := hdir
  rw [vsub_eq_sub, vsub_eq_sub] at ht
  refine ⟨-t, ?_⟩
  calc x = (x - p₀) + p₀ := (sub_add_cancel x p₀).symm
    _ = t • (p₀ - p₁) + p₀ := by rw [← ht]
    _ = (-t) • (p₁ - p₀) + p₀ := by rw [neg_smul, ← smul_neg, neg_sub]

private lemma not_collinear_exists_affineIndependent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} (hncol : ¬Collinear ℝ X) :
    ∃ p : Fin 3 → E, range p ⊆ X ∧ AffineIndependent ℝ p := by
  have h1 : ∀ p₀ p₁ : E, ∃ x ∈ X, x ∉ affineSpan ℝ ({p₀, p₁} : Set E) := by
    intro p₀ p₁
    by_contra hno
    push Not at hno
    exact hncol ((collinear_affineSpan_pair p₀ p₁).subset hno)
  have hX_ne : X.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    exact hncol (hemp ▸ collinear_empty ℝ E)
  obtain ⟨p₀, hp₀⟩ := hX_ne
  obtain ⟨p₁, hp₁, hp₁_not⟩ := h1 p₀ p₀
  have hp₀₁ : p₁ ≠ p₀ := fun h ↦
    hp₁_not (h ▸ subset_affineSpan ℝ ({p₀, p₀} : Set E) (mem_insert p₀ _))
  obtain ⟨p₂, hp₂, hp₂_not⟩ := h1 p₀ p₁
  refine ⟨![p₀, p₁, p₂], ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  · rw [affineIndependent_iff_not_collinear]
    intro hcol
    have hrange : range ![p₀, p₁, p₂] = ({p₀, p₁, p₂} : Set E) := by
      ext x
      simp only [mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.isValue, mem_insert_iff, mem_singleton_iff, IsEmpty.exists_iff, or_false]
      tauto
    rw [hrange] at hcol
    exact hp₂_not
      (hcol.mem_affineSpan_of_mem_of_ne (p₃ := p₂) (by simp) (by simp) (by simp) hp₀₁.symm)

private lemma bounded_isClosed_convex_unitRadius_connected {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Set E}
    (hbdd : Bornology.IsBounded Y) (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    (hncol : ¬Collinear ℝ Y) (hmeb : IsMinimalEnclosingBall Y 0 1) :
    ((unitDistGraph E).induce Y).Connected := by
  have hcomp : IsCompact Y := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hY_ne : Y.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    exact hncol (hemp ▸ collinear_empty ℝ E)
  have h0_Y : (0 : E) ∈ Y := hmeb.mem_of_isClosed_of_convex hclosed hconv hY_ne
  have h0_conv : (0 : E) ∈ convexHull ℝ (sphere 0 1 ∩ Y) :=
    isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact hY_ne hcomp hmeb
  obtain ⟨ι, _, z, w, hz_range, hz_aff, hw_pos, hw_sum, hz_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_conv
  have hcard_pos : 0 < Fintype.card ι := by
    rw [Fintype.card_pos_iff]
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [Finset.sum_eq_zero (fun i _ ↦ (hemp.false i).elim)] at hw_sum
    norm_num at hw_sum
  have hcard_ne1 : Fintype.card ι ≠ 1 := by
    intro h1
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 h1
    have hw1 : w i₀ = 1 := by
      have : ∑ i : ι, w i = w i₀ := Finset.sum_eq_single i₀
        (fun i _ hne ↦ absurd (hi₀ i) hne) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      linarith
    have hz0 : z i₀ = 0 := by
      have : ∑ i : ι, w i • z i = w i₀ • z i₀ := Finset.sum_eq_single i₀
        (fun i _ hne ↦ absurd (hi₀ i) hne) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      rw [this, hw1, one_smul] at hz_sum
      exact hz_sum
    have hsph := (hz_range (mem_range_self i₀)).1
    rw [hz0, mem_sphere, _root_.dist_self] at hsph
    norm_num at hsph
  have hcard_ge2 : 2 ≤ Fintype.card ι := by omega
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let z' : Fin (Fintype.card ι) → E := z ∘ e
  let w' : Fin (Fintype.card ι) → ℝ := w ∘ e
  have hz'_aff : AffineIndependent ℝ z' := hz_aff.comp_embedding e.toEmbedding
  have hz'_sph : ∀ j, dist 0 (z' j) = 1 := fun j ↦ by
    have h := mem_sphere.1 (hz_range (mem_range_self (e j))).1
    rwa [_root_.dist_comm] at h
  have hz'_Y : ∀ j, z' j ∈ Y := fun j ↦ (hz_range (mem_range_self (e j))).2
  have hw'_pos : ∀ j, 0 < w' j := fun j ↦ hw_pos (e j)
  have hw'_sum : ∑ j, w' j = 1 := by
    rw [← hw_sum]
    exact e.sum_comp w
  have hz'_sum : ∑ j, w' j • z' j = 0 := by
    rw [← hz_sum]
    exact e.sum_comp fun i ↦ w i • z i
  let GY := (unitDistGraph E).induce Y
  have h0_comb_z' : (0 : E) ∈ convexHull ℝ (range z') := by
    rw [← hz'_sum]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ (hw'_pos j).le) hw'_sum
      (fun j _ ↦ subset_convexHull ℝ _ (mem_range_self j))
  rcases Nat.eq_or_lt_of_le hcard_ge2 with hcard2 | hcard_gt2
  · let j₀ : Fin (Fintype.card ι) := ⟨0, by omega⟩
    let j₁ : Fin (Fintype.card ι) := ⟨1, by omega⟩
    have hj₀₁ : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    have huniv2 : (Finset.univ : Finset (Fin (Fintype.card ι))) = {j₀, j₁} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff,
        j₀, j₁]
      omega
    have hw'_sum2 : w' j₀ + w' j₁ = 1 := by
      rw [← hw'_sum, huniv2, Finset.sum_pair hj₀₁]
    have hz'_sum2 : w' j₀ • z' j₀ + w' j₁ • z' j₁ = 0 := by
      rw [← hz'_sum, huniv2, Finset.sum_pair hj₀₁]
    have hw'_half : w' j₀ = 1 / 2 ∧ w' j₁ = 1 / 2 := by
      have hnorm : ‖w' j₀ • z' j₀‖ = ‖w' j₁ • z' j₁‖ := by
        have : w' j₀ • z' j₀ = -(w' j₁ • z' j₁) := eq_neg_of_add_eq_zero_left hz'_sum2
        rw [this, norm_neg]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hw'_pos j₀).le,
        Real.norm_of_nonneg (hw'_pos j₁).le, ← dist_zero_left, ← dist_zero_left,
        hz'_sph j₀, hz'_sph j₁, mul_one, mul_one] at hnorm
      exact ⟨by linarith, by linarith⟩
    have h0_mid : (0 : E) = midpoint ℝ (z' j₀) (z' j₁) := by
      rw [← hz'_sum2, hw'_half.1, hw'_half.2, midpoint_eq_smul_add, smul_add]
      norm_num
    have hd01 : dist (z' j₀) (z' j₁) = 2 := by
      rw [dist_eq_norm]
      have hdiff : z' j₀ - z' j₁ = (2 : ℝ) • z' j₀ := by
        have : z' j₀ + z' j₁ = 0 := by
          have := hz'_sum2; rw [hw'_half.1, hw'_half.2] at this
          have h2 := congrArg ((2 : ℝ) • ·) this
          simp only [smul_add, smul_smul, smul_zero] at h2
          norm_num at h2
          exact h2
        calc z' j₀ - z' j₁ = z' j₀ + z' j₀ - (z' j₀ + z' j₁) := by abel
          _ = (2 : ℝ) • z' j₀ := by rw [this, sub_zero, two_smul]
      rw [hdiff, norm_smul, Real.norm_of_nonneg zero_le_two, ← dist_zero_left, hz'_sph j₀]
      norm_num
    have hex_P : ∃ P ∈ Y, P ∉ affineSpan ℝ ({z' j₀, z' j₁} : Set E) := by
      by_contra hno
      push Not at hno
      exact hncol ((collinear_affineSpan_pair (z' j₀) (z' j₁)).subset hno)
    obtain ⟨P, hP_Y, hP_not_aff⟩ := hex_P
    let P' : E := (1 / 4 : ℝ) • P
    have hP'_Y : P' ∈ Y := by
      have : P' = (3 / 4 : ℝ) • (0 : E) + (1 / 4 : ℝ) • P := by simp [P']
      rw [this]
      exact hconv h0_Y hP_Y (by norm_num) (by norm_num) (by norm_num)
    have hP'_not_aff : P' ∉ affineSpan ℝ ({z' j₀, z' j₁} : Set E) := by
      intro hmem
      have h0_aff : (0 : E) ∈ affineSpan ℝ ({z' j₀, z' j₁} : Set E) := by
        rw [h0_mid, midpoint_eq_smul_add]
        have hp₀ := subset_affineSpan ℝ ({z' j₀, z' j₁} : Set E) (mem_insert _ _)
        have hp₁ := subset_affineSpan ℝ ({z' j₀, z' j₁} : Set E)
          (mem_insert_of_mem _ (mem_singleton _))
        have heq : (⅟2 : ℝ) • (z' j₀ + z' j₁) = (⅟2 : ℝ) • (z' j₁ - z' j₀) + z' j₀ := by
          calc (⅟2 : ℝ) • (z' j₀ + z' j₁) = (⅟2 : ℝ) • z' j₀ + (⅟2 : ℝ) • z' j₁ := smul_add _ _ _
            _ = ((1 : ℝ) - ⅟2) • z' j₀ + (⅟2 : ℝ) • z' j₁ := by norm_num
            _ = (⅟2 : ℝ) • (z' j₁ - z' j₀) + z' j₀ := by module
        rw [heq]
        exact AffineSubspace.smul_vsub_vadd_mem _ _ hp₁ hp₀ hp₀
      have hP_eq : P = (4 : ℝ) • (P' - (0 : E)) + (0 : E) := by
        dsimp [P']; module
      rw [hP_eq] at hP_not_aff
      exact hP_not_aff (AffineSubspace.smul_vsub_vadd_mem _ 4 hmem h0_aff h0_aff)
    have haffT : AffineIndependent ℝ ![z' j₀, z' j₁, P'] := by
      rw [affineIndependent_iff_not_collinear]
      intro hcol
      have hrange : range ![z' j₀, z' j₁, P'] = ({z' j₀, z' j₁, P'} : Set E) := by
        ext x
        simp only [mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          Fin.isValue, mem_insert_iff, mem_singleton_iff, IsEmpty.exists_iff, or_false]
        tauto
      rw [hrange] at hcol
      have hp01_ne : z' j₀ ≠ z' j₁ := hz'_aff.injective.ne hj₀₁
      exact hP'_not_aff
        (hcol.mem_affineSpan_of_mem_of_ne (p₃ := P') (by simp) (by simp) (by simp) hp01_ne)
    let T : Affine.Simplex ℝ E 2 := ⟨![z' j₀, z' j₁, P'], haffT⟩
    have hT_sub : T.closedInterior ⊆ Y := by
      rw [← T.convexHull_eq_closedInterior]
      refine convexHull_min ?_ hconv
      rintro _ ⟨m, rfl⟩
      fin_cases m
      · exact hz'_Y j₀
      · exact hz'_Y j₁
      · exact hP'_Y
    have h0_T : (0 : E) ∈ T.closedInterior := by
      rw [h0_mid, midpoint_eq_smul_add, smul_add, ← T.convexHull_eq_closedInterior]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self (0 : Fin 3)))
        (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3)))
        (by norm_num) (by norm_num) (by norm_num)
    have hobt : IsObtuseTriangle T := by
      refine ⟨2, 0, 1, by decide, by decide, by decide, ?_⟩
      simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecTail, Function.comp, Matrix.vecHead]
      have hdiff1 : z' j₁ - P' = -z' j₀ - P' := by
        have : z' j₁ = -z' j₀ := by
          have h2 := congrArg ((2 : ℝ) • ·) h0_mid
          simp only [smul_zero, midpoint_eq_smul_add, smul_add, smul_smul] at h2
          norm_num at h2
          exact eq_neg_of_add_eq_zero_right h2.symm
        rw [this]
      rw [hdiff1, inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right,
        inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm P' (z' j₀)]
      have hnorm0 : ‖z' j₀‖ = 1 := by rw [← dist_zero_left, hz'_sph j₀]
      have hnormP' : ‖P'‖ ≤ 1 / 4 := by
        dsimp [P']
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        have hP1 : ‖P‖ ≤ 1 := by
          have hd := hmeb.1.dist_le hP_Y
          rwa [dist_zero_left] at hd
        linarith
      rw [hnorm0]
      nlinarith [norm_nonneg P']
    have hmeb_T : IsMinimalEnclosingBall T.closedInterior 0 1 := by
      refine ⟨⟨zero_le_one, fun x hx ↦ hmeb.1.2 (hT_sub hx)⟩, fun w s hws ↦ ?_⟩
      have hsub_pair : ({z' j₀, z' j₁} : Set E) ⊆ T.closedInterior := by
        rintro x (rfl | rfl)
        · exact T.point_mem_closedInterior 0
        · exact T.point_mem_closedInterior 1
      have hsphere : ({z' j₀, z' j₁} : Set E) ⊆ sphere 0 1 := by
        rintro x (rfl | rfl)
        · exact mem_sphere.2 (_root_.dist_comm 0 (z' j₀) ▸ hz'_sph j₀)
        · exact mem_sphere.2 (_root_.dist_comm 0 (z' j₁) ▸ hz'_sph j₁)
      have h0_pair : (0 : E) ∈ convexHull ℝ ({z' j₀, z' j₁} : Set E) := by
        rw [← hz'_sum2]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (hw'_pos j₀).le (hw'_pos j₁).le hw'_sum2
      have hmeb_pair := isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere hsphere h0_pair
      exact hmeb_pair.2 w s ⟨hws.1, hsub_pair.trans hws.2⟩
    have hT_conn := obtuseTriangle_connected T hobt hmeb_T
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨0, h0_Y⟩, fun y ↦ ?_⟩
    have hy_cov : y.1 ∈ ⋃ P ∈ range z', perpHalfSpace 0 P := by
      rw [iUnion_perpHalfSpace_eq_univ h0_comb_z']; exact mem_univ y.1
    simp only [mem_iUnion, mem_range, exists_prop, exists_exists_eq_and] at hy_cov
    obtain ⟨j, hy_half⟩ := hy_cov
    obtain ⟨Q, hQ_seg, hd_yQ⟩ :=
      exists_dist_eq_one_on_segment_of_mem_perpHalfSpace (hz'_sph j) hy_half (hmeb.1.2 y.2)
    have hQ_T : Q ∈ T.closedInterior := by
      rw [← T.convexHull_eq_closedInterior]
      refine (convex_convexHull ℝ _).segment_subset
        (T.convexHull_eq_closedInterior ▸ h0_T)
        (T.convexHull_eq_closedInterior ▸ ?_) hQ_seg
      have hj_cases : j = j₀ ∨ j = j₁ := by
        have := Finset.mem_univ j
        rw [huniv2, Finset.mem_insert, Finset.mem_singleton] at this
        exact this
      rcases hj_cases with rfl | rfl
      · exact T.point_mem_closedInterior 0
      · exact T.point_mem_closedInterior 1
    have hreach_Q := unitDistInduce_reachable_of_isometry isometry_id hT_sub
      (hT_conn ⟨0, h0_T⟩ ⟨Q, hQ_T⟩)
    have hadj : GY.Adj ⟨Q, hT_sub hQ_T⟩ y := by
      change dist Q y.1 = 1; rwa [_root_.dist_comm]
    exact hreach_Q.trans (Adj.reachable hadj)
  · set k : ℕ := Fintype.card ι - 1
    have hk_ge2 : 2 ≤ k := by omega
    have hk_eq : k + 1 = Fintype.card ι := by omega
    let e' : Fin (k + 1) ≃ Fin (Fintype.card ι) := finCongr hk_eq
    let z'' : Fin (k + 1) → E := z' ∘ e'
    have hz''_aff : AffineIndependent ℝ z'' := hz'_aff.comp_embedding e'.toEmbedding
    let S : Affine.Simplex ℝ E k := ⟨z'', hz''_aff⟩
    have hS_sub : S.closedInterior ⊆ Y := by
      rw [← S.convexHull_eq_closedInterior]
      refine convexHull_min ?_ hconv
      rintro _ ⟨m, rfl⟩
      exact hz'_Y (e' m)
    have h0_S : (0 : E) ∈ S.closedInterior := by
      rw [← S.convexHull_eq_closedInterior]
      have hrange_eq : range z'' = range z' := by
        ext x
        exact ⟨fun ⟨m, hm⟩ ↦ ⟨e' m, hm⟩, fun ⟨j, hj⟩ ↦ ⟨e'.symm j, by simp [z'', hj]⟩⟩
      rw [hrange_eq]
      exact h0_comb_z'
    have hmeb_S : IsMinimalEnclosingBall S.closedInterior 0 1 := by
      rw [← S.convexHull_eq_closedInterior] at h0_S ⊢
      refine isMinimalEnclosingBall_convexHull_iff.2
        (isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere ?_ h0_S)
      rintro _ ⟨m, rfl⟩
      exact mem_sphere.2 (_root_.dist_comm 0 (z'' m) ▸ hz'_sph (e' m))
    have hS_conn := simplex_connected hk_ge2 S hmeb_S
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨0, h0_Y⟩, fun y ↦ ?_⟩
    have hy_cov : y.1 ∈ ⋃ P ∈ range z', perpHalfSpace 0 P := by
      rw [iUnion_perpHalfSpace_eq_univ h0_comb_z']; exact mem_univ y.1
    simp only [mem_iUnion, mem_range, exists_prop, exists_exists_eq_and] at hy_cov
    obtain ⟨j, hy_half⟩ := hy_cov
    obtain ⟨Q, hQ_seg, hd_yQ⟩ :=
      exists_dist_eq_one_on_segment_of_mem_perpHalfSpace (hz'_sph j) hy_half (hmeb.1.2 y.2)
    have hQ_S : Q ∈ S.closedInterior := by
      rw [← S.convexHull_eq_closedInterior]
      have hj_pt : S.points (e'.symm j) = z' j := by
        dsimp [S, z'']; rw [e'.apply_symm_apply]
      exact (convex_convexHull ℝ _).segment_subset
        (S.convexHull_eq_closedInterior ▸ h0_S)
        (S.convexHull_eq_closedInterior ▸ hj_pt ▸ S.point_mem_closedInterior (e'.symm j)) hQ_seg
    have hreach_Q := unitDistInduce_reachable_of_isometry isometry_id hS_sub
      (hS_conn ⟨0, h0_S⟩ ⟨Q, hQ_S⟩)
    have hadj : GY.Adj ⟨Q, hS_sub hQ_S⟩ y := by
      change dist Q y.1 = 1; rwa [_root_.dist_comm]
    exact hreach_Q.trans (Adj.reachable hadj)

private lemma not_collinear_vadd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hncol : ¬Collinear ℝ X) (c : E) : ¬Collinear ℝ (c +ᵥ X) := by
  obtain ⟨p, hp_sub, hp_aff⟩ := not_collinear_exists_affineIndependent hncol
  let q : Fin 3 → E := fun i ↦ c +ᵥ p i
  have hq_sub : range q ⊆ c +ᵥ X := by
    rintro _ ⟨i, rfl⟩
    exact ⟨p i, hp_sub (mem_range_self i), rfl⟩
  have hq_aff : AffineIndependent ℝ q := by
    rw [affineIndependent_iff] at hp_aff ⊢
    intro s w hw_sum hw_comb
    refine hp_aff s w hw_sum ?_
    have h1 : ∑ i ∈ s, w i • q i = (∑ i ∈ s, w i) • c + ∑ i ∈ s, w i • p i := by
      simp_rw [q, vadd_eq_add, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
    rw [h1, hw_sum, zero_smul, zero_add] at hw_comb
    exact hw_comb
  intro hcol
  exact affineIndependent_iff_not_collinear.1 hq_aff (hcol.subset hq_sub)

private lemma not_collinear_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hncol : ¬Collinear ℝ X) {c : ℝ} (hc : c ≠ 0) : ¬Collinear ℝ (c • X) := by
  obtain ⟨p, hp_sub, hp_aff⟩ := not_collinear_exists_affineIndependent hncol
  let q : Fin 3 → E := fun i ↦ c • p i
  have hq_sub : range q ⊆ c • X := by
    rintro _ ⟨i, rfl⟩
    exact ⟨p i, hp_sub (mem_range_self i), rfl⟩
  have hq_aff : AffineIndependent ℝ q := by
    rw [affineIndependent_iff] at hp_aff ⊢
    intro s w hw_sum hw_comb
    refine hp_aff s w hw_sum ?_
    have h1 : ∑ i ∈ s, w i • q i = c • ∑ i ∈ s, w i • p i := by
      simp_rw [q, smul_comm _ c, ← Finset.smul_sum]
    rw [h1, smul_eq_zero] at hw_comb
    exact hw_comb.resolve_left hc
  intro hcol
  exact affineIndependent_iff_not_collinear.1 hq_aff (hcol.subset hq_sub)

private lemma bounded_isClosed_convex_unitRadius_ediam_lt_top {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y₁ : Set E}
    (hbdd : Bornology.IsBounded Y₁) (hclosed : IsClosed Y₁) (hconv : Convex ℝ Y₁)
    (hncol : ¬Collinear ℝ Y₁) (hmeb : IsMinimalEnclosingBall Y₁ 0 1)
    (hconn : ((unitDistGraph E).induce Y₁).Connected) :
    ((unitDistGraph E).induce Y₁).ediam < ⊤ := by
  have hY₁_ne : Y₁.Nonempty := nonempty_subtype.1 hconn.nonempty
  have h0_Y₁ : (0 : E) ∈ Y₁ := hmeb.mem_of_isClosed_of_convex hclosed hconv hY₁_ne
  have hcomp_Y₁ : IsCompact Y₁ := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have h0_conv : (0 : E) ∈ convexHull ℝ (sphere 0 1 ∩ Y₁) :=
    isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact hY₁_ne hcomp_Y₁ hmeb
  obtain ⟨ι, _, z, w, hz_range, hz_aff, hw_pos, hw_sum, hz_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_conv
  have hcard_pos : 0 < Fintype.card ι := by
    rw [Fintype.card_pos_iff]
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [Finset.sum_eq_zero (fun i _ ↦ (hemp.false i).elim)] at hw_sum
    norm_num at hw_sum
  have hcard_ne1 : Fintype.card ι ≠ 1 := by
    intro h1
    obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.1 h1
    have hw1 : w i₀ = 1 := by
      have : ∑ i : ι, w i = w i₀ := Finset.sum_eq_single i₀
        (fun i _ hne ↦ absurd (hi₀ i) hne) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      linarith
    have hz0 : z i₀ = 0 := by
      have : ∑ i : ι, w i • z i = w i₀ • z i₀ := Finset.sum_eq_single i₀
        (fun i _ hne ↦ absurd (hi₀ i) hne) (fun h ↦ absurd (Finset.mem_univ i₀) h)
      rw [this, hw1, one_smul] at hz_sum
      exact hz_sum
    have hsph := (hz_range (mem_range_self i₀)).1
    rw [hz0, mem_sphere, _root_.dist_self] at hsph
    norm_num at hsph
  have hcard_ge2 : 2 ≤ Fintype.card ι := by omega
  let GY₁ := (unitDistGraph E).induce Y₁
  have h0_comb_z : (0 : E) ∈ convexHull ℝ (range z) := by
    rw [← hz_sum]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum
      (fun i _ ↦ subset_convexHull ℝ _ (mem_range_self i))
  have hz_sph : ∀ i, dist 0 (z i) = 1 := fun i ↦ by
    have h := mem_sphere.1 (hz_range (mem_range_self i)).1
    rwa [_root_.dist_comm] at h
  have hz_Y₁ : ∀ i, z i ∈ Y₁ := fun i ↦ (hz_range (mem_range_self i)).2
  rcases Nat.eq_or_lt_of_le hcard_ge2 with hcard2 | hcard_gt2
  · let e : Fin 2 ≃ ι := (finCongr hcard2).trans (Fintype.equivFin ι).symm
    let p₀ := z (e 0)
    let p₁ := z (e 1)
    have hp₀₁ : p₀ ≠ p₁ := hz_aff.injective.ne (e.injective.ne (by decide))
    have hw_sum2 : w (e 0) + w (e 1) = 1 := by
      rw [← hw_sum, ← e.sum_comp w, Fin.sum_univ_two]
    have hz_sum2 : w (e 0) • p₀ + w (e 1) • p₁ = 0 := by
      rw [← hz_sum, ← e.sum_comp fun i ↦ w i • z i, Fin.sum_univ_two]
    have hw_half : w (e 0) = 1 / 2 ∧ w (e 1) = 1 / 2 := by
      have hnorm : ‖w (e 0) • p₀‖ = ‖w (e 1) • p₁‖ := by
        have : w (e 0) • p₀ = -(w (e 1) • p₁) := eq_neg_of_add_eq_zero_left hz_sum2
        rw [this, norm_neg]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hw_pos _).le,
        Real.norm_of_nonneg (hw_pos _).le, ← dist_zero_left, ← dist_zero_left,
        hz_sph _, hz_sph _, mul_one, mul_one] at hnorm
      exact ⟨by linarith, by linarith⟩
    have h0_mid : (0 : E) = midpoint ℝ p₀ p₁ := by
      rw [← hz_sum2, hw_half.1, hw_half.2, midpoint_eq_smul_add, smul_add]
      norm_num
    have hex_P : ∃ P ∈ Y₁, P ∉ affineSpan ℝ ({p₀, p₁} : Set E) := by
      by_contra hno
      push Not at hno
      exact hncol ((collinear_affineSpan_pair p₀ p₁).subset hno)
    obtain ⟨P, hP_Y₁, hP_not_aff⟩ := hex_P
    let P' : E := (1 / 4 : ℝ) • P
    have hP'_Y₁ : P' ∈ Y₁ := by
      have : P' = (3 / 4 : ℝ) • (0 : E) + (1 / 4 : ℝ) • P := by simp [P']
      rw [this]
      exact hconv h0_Y₁ hP_Y₁ (by norm_num) (by norm_num) (by norm_num)
    have haffT : AffineIndependent ℝ ![p₀, p₁, P'] := by
      rw [affineIndependent_iff_not_collinear]
      intro hcol
      have hrange : range ![p₀, p₁, P'] = ({p₀, p₁, P'} : Set E) := by
        ext x
        simp only [mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          Fin.isValue, mem_insert_iff, mem_singleton_iff, IsEmpty.exists_iff, or_false]
        tauto
      rw [hrange] at hcol
      have h0_aff : (0 : E) ∈ affineSpan ℝ ({p₀, p₁} : Set E) := by
        rw [h0_mid, midpoint_eq_smul_add]
        have hp₀ := subset_affineSpan ℝ ({p₀, p₁} : Set E) (mem_insert _ _)
        have hp₁ := subset_affineSpan ℝ ({p₀, p₁} : Set E)
          (mem_insert_of_mem _ (mem_singleton _))
        have heq : (⅟2 : ℝ) • (p₀ + p₁) = (⅟2 : ℝ) • (p₁ - p₀) + p₀ := by
          calc (⅟2 : ℝ) • (p₀ + p₁) = (⅟2 : ℝ) • p₀ + (⅟2 : ℝ) • p₁ := smul_add _ _ _
            _ = ((1 : ℝ) - ⅟2) • p₀ + (⅟2 : ℝ) • p₁ := by norm_num
            _ = (⅟2 : ℝ) • (p₁ - p₀) + p₀ := by module
        rw [heq]
        exact AffineSubspace.smul_vsub_vadd_mem _ _ hp₁ hp₀ hp₀
      have hP'_not : P' ∉ affineSpan ℝ ({p₀, p₁} : Set E) := by
        intro hm
        have hP_eq : P = (4 : ℝ) • (P' - (0 : E)) + (0 : E) := by dsimp [P']; module
        rw [hP_eq] at hP_not_aff
        exact hP_not_aff (AffineSubspace.smul_vsub_vadd_mem _ 4 hm h0_aff h0_aff)
      exact hP'_not
        (hcol.mem_affineSpan_of_mem_of_ne (p₃ := P') (by simp) (by simp) (by simp) hp₀₁)
    let T : Affine.Simplex ℝ E 2 := ⟨![p₀, p₁, P'], haffT⟩
    have hT_sub : T.closedInterior ⊆ Y₁ := by
      rw [← T.convexHull_eq_closedInterior]
      refine convexHull_min ?_ hconv
      rintro _ ⟨m, rfl⟩
      fin_cases m <;> [exact hz_Y₁ _; exact hz_Y₁ _; exact hP'_Y₁]
    have h0_T : (0 : E) ∈ T.closedInterior := by
      rw [h0_mid, midpoint_eq_smul_add, smul_add, ← T.convexHull_eq_closedInterior]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_range_self (0 : Fin 3)))
        (subset_convexHull ℝ _ (mem_range_self (1 : Fin 3)))
        (by norm_num) (by norm_num) (by norm_num)
    have hobt : IsObtuseTriangle T := by
      refine ⟨2, 0, 1, by decide, by decide, by decide, ?_⟩
      simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_succ, Matrix.vecTail, Function.comp, Matrix.vecHead]
      have hp₁_neg : p₁ = -p₀ := by
        have h2 := congrArg ((2 : ℝ) • ·) h0_mid
        simp only [smul_zero, midpoint_eq_smul_add, smul_add, smul_smul] at h2
        norm_num at h2
        exact eq_neg_of_add_eq_zero_right h2.symm
      have hdiff1 : p₁ - P' = -p₀ - P' := by rw [hp₁_neg]
      rw [hdiff1, inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right,
        inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm P' p₀]
      have hnorm0 : ‖p₀‖ = 1 := by rw [← dist_zero_left, hz_sph _]
      have hnormP' : ‖P'‖ ≤ 1 / 4 := by
        dsimp [P']
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        have hP1 : ‖P‖ ≤ 1 := by
          have hd := hmeb.1.dist_le hP_Y₁
          rwa [dist_zero_left] at hd
        linarith
      rw [hnorm0]
      nlinarith [norm_nonneg P']
    have hmeb_T : IsMinimalEnclosingBall T.closedInterior 0 1 := by
      refine ⟨⟨zero_le_one, fun x hx ↦ hmeb.1.2 (hT_sub hx)⟩, fun w s hws ↦ ?_⟩
      have hsub_pair : ({p₀, p₁} : Set E) ⊆ T.closedInterior := by
        rintro x (rfl | rfl)
        · exact T.point_mem_closedInterior 0
        · exact T.point_mem_closedInterior 1
      have hsphere : ({p₀, p₁} : Set E) ⊆ sphere 0 1 := by
        rintro x (rfl | rfl)
        · exact mem_sphere.2 (_root_.dist_comm 0 p₀ ▸ hz_sph _)
        · exact mem_sphere.2 (_root_.dist_comm 0 p₁ ▸ hz_sph _)
      have h0_pair : (0 : E) ∈ convexHull ℝ ({p₀, p₁} : Set E) := by
        rw [← hz_sum2]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp)) (hw_pos _).le (hw_pos _).le hw_sum2
      exact (isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere hsphere h0_pair).2
        w s ⟨hws.1, hsub_pair.trans hws.2⟩
    have hT_fin := obtuseTriangle_ediam_lt_top T hobt hmeb_T
    have hT_conn := obtuseTriangle_connected T hobt hmeb_T
    set BT : ℕ := ((unitDistGraph E).induce T.closedInterior).ediam.toNat
    refine lt_of_le_of_lt (ediam_le_of_edist_le (k := 2 * (BT + 1)) fun u v ↦ ?_)
      (ENat.natCast_lt_top _)
    have h_to_0 : ∀ y : Y₁, GY₁.dist ⟨0, h0_Y₁⟩ y ≤ BT + 1 := by
      intro y
      have hy_cov : y.1 ∈ ⋃ P ∈ range z, perpHalfSpace 0 P := by
        rw [iUnion_perpHalfSpace_eq_univ h0_comb_z]; exact mem_univ y.1
      simp only [mem_iUnion, mem_range, exists_prop, exists_exists_eq_and] at hy_cov
      obtain ⟨i, hy_half⟩ := hy_cov
      obtain ⟨Q, hQ_seg, hd_yQ⟩ :=
        exists_dist_eq_one_on_segment_of_mem_perpHalfSpace (hz_sph i) hy_half (hmeb.1.2 y.2)
      have hQ_T : Q ∈ T.closedInterior := by
        rw [← T.convexHull_eq_closedInterior]
        refine (convex_convexHull ℝ _).segment_subset
          (T.convexHull_eq_closedInterior ▸ h0_T) (T.convexHull_eq_closedInterior ▸ ?_) hQ_seg
        have hi_eq : i = e 0 ∨ i = e 1 := by
          obtain ⟨m, hm⟩ : ∃ m : Fin 2, e.symm i = m := ⟨e.symm i, rfl⟩
          fin_cases m
          · exact Or.inl (by rw [← e.apply_symm_apply i, hm]; rfl)
          · exact Or.inr (by rw [← e.apply_symm_apply i, hm]; rfl)
        rcases hi_eq with rfl | rfl
        · exact T.point_mem_closedInterior 0
        · exact T.point_mem_closedInterior 1
      have hQT_le : ((unitDistGraph E).induce T.closedInterior).dist ⟨0, h0_T⟩ ⟨Q, hQ_T⟩ ≤ BT := by
        have hle : (((unitDistGraph E).induce T.closedInterior).dist ⟨0, h0_T⟩ ⟨Q, hQ_T⟩ : ℕ∞) ≤
            ((unitDistGraph E).induce T.closedInterior).ediam := by
          rw [(hT_conn ⟨0, h0_T⟩ ⟨Q, hQ_T⟩).coe_dist_eq_edist]
          exact le_iSup_of_le ⟨0, h0_T⟩ (le_iSup_of_le ⟨Q, hQ_T⟩ le_rfl)
        rw [← ENat.natCast_toNat hT_fin.ne] at hle
        exact Nat.cast_le.1 hle
      have hadj : GY₁.Adj ⟨Q, hT_sub hQ_T⟩ y := by
        change dist Q y.1 = 1; rwa [_root_.dist_comm]
      have hreach_0Q := unitDistInduce_reachable_of_isometry isometry_id hT_sub
        (hT_conn ⟨0, h0_T⟩ ⟨Q, hQ_T⟩)
      have hdist_0Q := unitDistInduce_dist_le_of_isometry isometry_id hT_sub
        (hT_conn ⟨0, h0_T⟩ ⟨Q, hQ_T⟩)
      have htri := hreach_0Q.dist_triangle_left y
      dsimp only [GY₁, id_eq] at hdist_0Q htri ⊢
      rw [((unitDistGraph E).induce Y₁).dist_eq_one_iff_adj.2 hadj] at htri
      omega
    have hu : ((unitDistGraph E).induce Y₁).dist u ⟨0, h0_Y₁⟩ ≤ BT + 1 := by
      rw [SimpleGraph.dist_comm]; exact h_to_0 u
    have hv := h_to_0 v
    have htri := (hconn ⟨0, h0_Y₁⟩ u).symm.dist_triangle_left v
    dsimp only [GY₁] at hv
    rw [← (hconn u v).coe_dist_eq_edist]
    exact_mod_cast (by omega : ((unitDistGraph E).induce Y₁).dist u v ≤ 2 * (BT + 1))
  · set k := Fintype.card ι - 1
    have hk_ge2 : 2 ≤ k := by omega
    have hk_card : k + 1 = Fintype.card ι := by omega
    let e : Fin (k + 1) ≃ ι := (finCongr hk_card).trans (Fintype.equivFin ι).symm
    let S : Affine.Simplex ℝ E k := ⟨z ∘ e, hz_aff.comp_embedding e.toEmbedding⟩
    have hS_sub : S.closedInterior ⊆ Y₁ := by
      rw [← S.convexHull_eq_closedInterior]
      refine convexHull_min ?_ hconv
      rintro _ ⟨j, rfl⟩
      exact hz_Y₁ (e j)
    let w' : Fin (k + 1) → ℝ := fun j ↦ w (e j)
    have hw'_sum : ∑ j : Fin (k + 1), w' j = 1 := by
      rw [← hw_sum]
      exact e.sum_comp w
    have h0_combS : Finset.univ.affineCombination ℝ S.points w' = 0 := by
      rw [Finset.affineCombination_eq_linear_combination Finset.univ S.points w' hw'_sum,
        ← hz_sum]
      exact e.sum_comp fun i ↦ w i • z i
    have h0_S_int : (0 : E) ∈ S.interior := by
      rw [← h0_combS, S.affineCombination_mem_interior_iff hw'_sum]
      have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      intro j
      obtain ⟨j', hjj'⟩ := exists_ne j
      refine ⟨hw_pos (e j), ?_⟩
      rw [← hw'_sum]
      exact Finset.single_lt_sum hjj' (Finset.mem_univ j) (Finset.mem_univ j')
        (hw_pos (e j')) (fun l _ _ ↦ (hw_pos (e l)).le)
    have h0_S : (0 : E) ∈ S.closedInterior := S.interior_subset_closedInterior h0_S_int
    have hS_sph : range S.points ⊆ sphere 0 1 := by
      rintro _ ⟨j, rfl⟩
      exact mem_sphere.2 (_root_.dist_comm 0 (z (e j)) ▸ hz_sph (e j))
    have hmeb_S : IsMinimalEnclosingBall S.closedInterior 0 1 := by
      rw [← S.convexHull_eq_closedInterior] at h0_S ⊢
      exact isMinimalEnclosingBall_convexHull_iff.2
        (isMinimalEnclosingBall_of_mem_convexHull_of_subset_sphere hS_sph h0_S)
    have hwell_S : IsWellCenteredSimplex S := ⟨0, 1, hmeb_S, h0_S_int⟩
    have hS_fin := wellCenteredSimplex_ediam_lt_top hk_ge2 S hwell_S hmeb_S
    have hS_conn := wellCenteredSimplex_connected hk_ge2 S hwell_S hmeb_S
    set BS : ℕ := ((unitDistGraph E).induce S.closedInterior).ediam.toNat
    refine lt_of_le_of_lt (ediam_le_of_edist_le (k := 2 * (BS + 1)) fun u v ↦ ?_)
      (ENat.natCast_lt_top _)
    have h_to_0 : ∀ y : Y₁, GY₁.dist ⟨0, h0_Y₁⟩ y ≤ BS + 1 := by
      intro y
      have hy_cov : y.1 ∈ ⋃ P ∈ range z, perpHalfSpace 0 P := by
        rw [iUnion_perpHalfSpace_eq_univ h0_comb_z]; exact mem_univ y.1
      simp only [mem_iUnion, mem_range, exists_prop, exists_exists_eq_and] at hy_cov
      obtain ⟨i, hy_half⟩ := hy_cov
      obtain ⟨Q, hQ_seg, hd_yQ⟩ :=
        exists_dist_eq_one_on_segment_of_mem_perpHalfSpace (hz_sph i) hy_half (hmeb.1.2 y.2)
      have hQ_S : Q ∈ S.closedInterior := by
        rw [← S.convexHull_eq_closedInterior]
        refine (convex_convexHull ℝ _).segment_subset
          (S.convexHull_eq_closedInterior ▸ h0_S) (S.convexHull_eq_closedInterior ▸ ?_) hQ_seg
        have hzi : z i = S.points (e.symm i) := by simp [S]
        rw [hzi]
        exact S.point_mem_closedInterior (e.symm i)
      have hQS_le : ((unitDistGraph E).induce S.closedInterior).dist ⟨0, h0_S⟩ ⟨Q, hQ_S⟩ ≤ BS := by
        have hle : (((unitDistGraph E).induce S.closedInterior).dist ⟨0, h0_S⟩ ⟨Q, hQ_S⟩ : ℕ∞) ≤
            ((unitDistGraph E).induce S.closedInterior).ediam := by
          rw [(hS_conn ⟨0, h0_S⟩ ⟨Q, hQ_S⟩).coe_dist_eq_edist]
          exact le_iSup_of_le ⟨0, h0_S⟩ (le_iSup_of_le ⟨Q, hQ_S⟩ le_rfl)
        rw [← ENat.natCast_toNat hS_fin.ne] at hle
        exact Nat.cast_le.1 hle
      have hadj : GY₁.Adj ⟨Q, hS_sub hQ_S⟩ y := by
        change dist Q y.1 = 1; rwa [_root_.dist_comm]
      have hreach_0Q := unitDistInduce_reachable_of_isometry isometry_id hS_sub
        (hS_conn ⟨0, h0_S⟩ ⟨Q, hQ_S⟩)
      have hdist_0Q := unitDistInduce_dist_le_of_isometry isometry_id hS_sub
        (hS_conn ⟨0, h0_S⟩ ⟨Q, hQ_S⟩)
      have htri := hreach_0Q.dist_triangle_left y
      dsimp only [GY₁, id_eq] at hdist_0Q htri ⊢
      rw [((unitDistGraph E).induce Y₁).dist_eq_one_iff_adj.2 hadj] at htri
      omega
    have hu : ((unitDistGraph E).induce Y₁).dist u ⟨0, h0_Y₁⟩ ≤ BS + 1 := by
      rw [SimpleGraph.dist_comm]; exact h_to_0 u
    have hv := h_to_0 v
    have htri := (hconn ⟨0, h0_Y₁⟩ u).symm.dist_triangle_left v
    dsimp only [GY₁] at hv
    rw [← (hconn u v).coe_dist_eq_edist]
    exact_mod_cast (by omega : ((unitDistGraph E).induce Y₁).dist u v ≤ 2 * (BS + 1))

private lemma bounded_isClosed_convex_connected_and_ediam_lt_top {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hX : X.Nonempty) (hbdd : Bornology.IsBounded X) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (hr1 : 1 ≤ enclosingERadius X) (hncol : ¬Collinear ℝ X) :
    ((unitDistGraph E).induce X).Connected ∧
      ((unitDistGraph E).induce X).ediam < ⊤ := by
  obtain ⟨⟨C, r⟩, hmeb, _⟩ := existsUnique_isMinimalEnclosingBall hX hbdd
  rw [enclosingERadius_eq_ofReal_of_isMinimalEnclosingBall hmeb] at hr1
  have hr_ge1 : 1 ≤ r := ENNReal.one_le_ofReal.1 hr1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
  let Y : Set E := (-C) +ᵥ X
  have hY_bdd : Bornology.IsBounded Y := hbdd.vadd (-C)
  have hY_closed : IsClosed Y := (Homeomorph.vadd (-C)).isClosed_image.2 hclosed
  have hY_conv : Convex ℝ Y := hconv.vadd (-C)
  have hY_ncol : ¬Collinear ℝ Y := not_collinear_vadd hncol (-C)
  have hmeb_Y : IsMinimalEnclosingBall Y 0 r := by
    refine ⟨⟨hmeb.1.1, ?_⟩, fun w s hws ↦ hmeb.2 (C + w) s ⟨hws.1, ?_⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall', dist_zero_left]
      have hd := hmeb.1.dist_le hx
      rwa [_root_.dist_comm, dist_eq_norm, sub_eq_neg_add] at hd
    · intro x hx
      have hd := hws.dist_le ⟨x, hx, rfl⟩
      rw [mem_closedBall']
      have h_eq : dist (C + w) x = dist w (-C + x) := by
        rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
      rwa [h_eq]
  let Y₁ : Set E := r⁻¹ • Y
  have hY₁_bdd : Bornology.IsBounded Y₁ := by
    refine (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]
    have hd := hmeb_Y.1.dist_le hy
    rwa [dist_zero_left] at hd
  have hY₁_closed : IsClosed Y₁ :=
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr_pos.ne')).isClosed_image.2 hY_closed
  have hY₁_conv : Convex ℝ Y₁ := hY_conv.smul r⁻¹
  have hY₁_ncol : ¬Collinear ℝ Y₁ := not_collinear_smul hY_ncol (inv_ne_zero hr_pos.ne')
  have hmeb_Y₁ : IsMinimalEnclosingBall Y₁ 0 1 := by
    have h := isMinimalEnclosingBall_smul_pos (inv_pos.2 hr_pos) hmeb_Y
    rwa [smul_zero, inv_mul_cancel₀ hr_pos.ne'] at h
  have hconn_Y₁ := bounded_isClosed_convex_unitRadius_connected
    hY₁_bdd hY₁_closed hY₁_conv hY₁_ncol hmeb_Y₁
  have hconn_rY₁ := scale_connected hY₁_bdd hY₁_conv hconn_Y₁ hr_ge1
  have hrY₁_eq : r • Y₁ = Y := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨r⁻¹ • y, ⟨y, hy, rfl⟩, smul_inv_smul₀ hr_pos.ne' y⟩⟩
    rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
    dsimp only
    rwa [smul_inv_smul₀ hr_pos.ne']
  have hconn_Y : ((unitDistGraph E).induce Y).Connected := hrY₁_eq ▸ hconn_rY₁
  have hconn_X : ((unitDistGraph E).induce X).Connected :=
    (unitDistInduce_vadd_connected_iff (-C) X).1 hconn_Y
  refine ⟨hconn_X, ?_⟩
  have h0_Y₁ : (0 : E) ∈ Y₁ :=
    hmeb_Y₁.mem_of_isClosed_of_convex hY₁_closed hY₁_conv (nonempty_subtype.1 hconn_Y₁.nonempty)
  have hY₁_fin := bounded_isClosed_convex_unitRadius_ediam_lt_top
    hY₁_bdd hY₁_closed hY₁_conv hY₁_ncol hmeb_Y₁ hconn_Y₁
  set B₁ : ℕ := ((unitDistGraph E).induce Y₁).ediam.toNat
  have hB₁ : ∀ x : Y₁, ((unitDistGraph E).induce Y₁).dist ⟨0, h0_Y₁⟩ x ≤ B₁ := by
    intro x
    have hle : (((unitDistGraph E).induce Y₁).dist ⟨0, h0_Y₁⟩ x : ℕ∞) ≤
        ((unitDistGraph E).induce Y₁).ediam := by
      rw [(hconn_Y₁ ⟨0, h0_Y₁⟩ x).coe_dist_eq_edist]
      exact le_iSup_of_le ⟨0, h0_Y₁⟩ (le_iSup_of_le x le_rfl)
    rw [← ENat.natCast_toNat hY₁_fin.ne] at hle
    exact Nat.cast_le.1 hle
  obtain ⟨hreach_r, hiter_dist⟩ := scale_connected_iter hY₁_conv h0_Y₁ hmeb_Y₁ le_rfl hconn_Y₁
    (Nat.ceil (r * 1)) hr_ge1 (by linarith [Nat.le_ceil (r * 1)])
  have hY_fin : ((unitDistGraph E).induce Y).ediam < ⊤ := by
    refine lt_of_le_of_lt (ediam_le_of_edist_le (k := 2 * (B₁ + Nat.ceil (r * 1))) fun u v ↦ ?_)
      (ENat.natCast_lt_top _)
    let u' : ↥(r • Y₁) := ⟨u.1, by rw [hrY₁_eq]; exact u.2⟩
    let v' : ↥(r • Y₁) := ⟨v.1, by rw [hrY₁_eq]; exact v.2⟩
    obtain ⟨xu, hxu⟩ := hiter_dist u'
    obtain ⟨xv, hxv⟩ := hiter_dist v'
    have hu_le : ((unitDistGraph E).induce (r • Y₁)).dist u' ⟨0, ⟨0, h0_Y₁, smul_zero r⟩⟩ ≤
        B₁ + Nat.ceil (r * 1) := by
      rw [SimpleGraph.dist_comm]; have := hB₁ xu; omega
    have hv_le : ((unitDistGraph E).induce (r • Y₁)).dist ⟨0, ⟨0, h0_Y₁, smul_zero r⟩⟩ v' ≤
        B₁ + Nat.ceil (r * 1) := by have := hB₁ xv; omega
    have hdist_eq : ((unitDistGraph E).induce Y).dist u v =
        ((unitDistGraph E).induce (r • Y₁)).dist u' v' := by
      refine le_antisymm ?_ ?_
      · exact unitDistInduce_dist_le_of_isometry isometry_id
          (fun y hy ↦ by rw [← hrY₁_eq]; exact hy) (hconn_rY₁ u' v')
      · exact unitDistInduce_dist_le_of_isometry isometry_id
          (fun y hy ↦ by rw [hrY₁_eq]; exact hy) (hconn_Y u v)
    have htri := (hreach_r ⟨0, ⟨0, h0_Y₁, smul_zero r⟩⟩ u').symm.dist_triangle_left v'
    dsimp only [B₁] at hu_le hv_le
    rw [← (hconn_Y u v).coe_dist_eq_edist, hdist_eq]
    exact_mod_cast (by omega : ((unitDistGraph E).induce (r • Y₁)).dist u' v' ≤
      2 * (((unitDistGraph E).induce Y₁).ediam.toNat + Nat.ceil (r * 1)))
  have hX_eq : C +ᵥ Y = X := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨-C + x, ⟨x, hx, rfl⟩, by simp⟩⟩
    rintro ⟨y, ⟨x', hx', rfl⟩, rfl⟩
    simpa using hx'
  rw [← hX_eq, unitDistInduce_vadd_ediam C Y]
  exact hY_fin

/-- **Theorem 4.3 (`\label{the:ConvexConnected}`, connectedness characterization)**: for a nonempty
closed convex subset `X` of a finite-dimensional real inner product space `E`, the induced
unit-distance subgraph `(unitDistGraph E).induce X` is connected if and only if either
`enclosingERadius X = 0` (i.e., `X` is a singleton) or `1 ≤ enclosingERadius X` and `X` is not
collinear (contains three affinely independent points). -/
theorem isClosed_convex_connected_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} (hX : X.Nonempty)
    (hclosed : IsClosed X) (hconv : Convex ℝ X) :
    ((unitDistGraph E).induce X).Connected ↔
      enclosingERadius X = 0 ∨ (1 ≤ enclosingERadius X ∧ ¬Collinear ℝ X) := by
  refine ⟨fun hconn ↦ ?_, fun hcond ↦ ?_⟩
  · rcases subsingleton_or_nontrivial X with hsub | hnt
    · exact Or.inl (enclosingERadius_eq_zero_iff_subsingleton.2 ((Set.subsingleton_coe X).1 hsub))
    · refine Or.inr ⟨?_, ?_⟩
      · by_contra hr_lt
        push Not at hr_lt
        have hbdd : Bornology.IsBounded X :=
          isBounded_of_enclosingERadius_lt_top (lt_of_lt_of_le hr_lt le_top)
        obtain ⟨⟨C, r⟩, hmeb, _⟩ := existsUnique_isMinimalEnclosingBall hX hbdd
        rw [enclosingERadius_eq_ofReal_of_isMinimalEnclosingBall hmeb] at hr_lt
        have hr1 : r < 1 := by
          by_contra h1
          push Not at h1
          exact not_le_of_gt hr_lt (ENNReal.one_le_ofReal.2 h1)
        have hC_X : C ∈ X := hmeb.mem_of_isClosed_of_convex hclosed hconv hX
        obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne12⟩ := hnt
        have hex_y : ∃ y ∈ X, y ≠ C := by
          by_cases h1 : x₁ = C
          · exact ⟨x₂, hx₂, fun h2 ↦ hne12 (Subtype.ext (h1.trans h2.symm))⟩
          · exact ⟨x₁, hx₁, h1⟩
        obtain ⟨y, hyX, hyC⟩ := hex_y
        obtain ⟨p⟩ := hconn ⟨C, hC_X⟩ ⟨y, hyX⟩
        cases p with
        | nil => exact hyC rfl
        | @cons _ z _ hadj _ =>
          have hd : dist C z.1 = 1 := hadj
          have hd_le : dist C z.1 ≤ r := hmeb.1.dist_le z.2
          linarith
      · intro hcol
        obtain ⟨x₀, hx₀⟩ := hX
        obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne12⟩ := hnt
        have hex_y : ∃ y₀ ∈ X, y₀ ≠ x₀ := by
          by_cases h1 : x₁ = x₀
          · exact ⟨x₂, hx₂, fun h2 ↦ hne12 (Subtype.ext (h1.trans h2.symm))⟩
          · exact ⟨x₁, hx₁, h1⟩
        obtain ⟨y₀, hy₀, hy₀_ne⟩ := hex_y
        rw [collinear_iff_of_mem hx₀] at hcol
        obtain ⟨v, hv⟩ := hcol
        obtain ⟨t₀, ht₀⟩ := hv y₀ hy₀
        have hv_ne : v ≠ 0 := by
          intro hv0
          rw [hv0, smul_zero, zero_vadd] at ht₀
          exact hy₀_ne ht₀
        let u : E := ‖v‖⁻¹ • v
        have hu_norm : ‖u‖ = 1 := by
          dsimp [u]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
        have hline : ∀ x ∈ X, ∃ s : ℝ, x = x₀ + s • u := by
          intro x hx
          obtain ⟨t, ht⟩ := hv x hx
          refine ⟨t * ‖v‖, ?_⟩
          rw [ht]
          dsimp [u]
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv_ne), mul_one, add_comm]
        have hwalk_int : ∀ {a b : X} (p : ((unitDistGraph E).induce X).Walk a b)
            {sa sb : ℝ}, a.1 = x₀ + sa • u → b.1 = x₀ + sb • u →
              ∃ n : ℤ, sb - sa = n := by
          intro a b p
          induction p with
          | nil =>
            intro sa sb ha hb
            have hdiff : (sb - sa) • u = 0 := by
              have h1 : x₀ + sa • u = x₀ + sb • u := ha.symm.trans hb
              have h2 : sa • u = sb • u := add_left_cancel h1
              rw [sub_smul, h2, sub_self]
            have h0 : sb - sa = 0 := by
              rcases smul_eq_zero.1 hdiff with h | hu0
              · exact h
              · exfalso; rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm
            exact ⟨0, by simp [h0]⟩
          | @cons a c b hadj p' ih =>
            intro sa sb ha hb
            obtain ⟨sc, hc⟩ := hline c.1 c.2
            have hd : dist a.1 c.1 = 1 := hadj
            rw [ha, hc, dist_eq_norm] at hd
            have hsub : (x₀ + sa • u) - (x₀ + sc • u) = (sa - sc) • u := by module
            rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_eq zero_le_one] at hd
            obtain ⟨n, hn⟩ := ih hc hb
            rcases hd with h1 | h2
            · refine ⟨n - 1, ?_⟩; push_cast; linarith
            · refine ⟨n + 1, ?_⟩; push_cast; linarith
        obtain ⟨p⟩ := hconn ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩
        cases p with
        | nil => exact hy₀_ne rfl
        | @cons _ w _ hadj _ =>
          obtain ⟨sw, hw⟩ := hline w.1 w.2
          have hd : dist x₀ w.1 = 1 := hadj
          rw [hw, dist_eq_norm] at hd
          have hsub : x₀ - (x₀ + sw • u) = (-sw) • u := by module
          rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_neg,
            abs_eq zero_le_one] at hd
          let m : E := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • w.1
          have hm_X : m ∈ X := hconv hx₀ w.2 (by norm_num) (by norm_num) (by norm_num)
          have hm_eq : m = x₀ + (sw / 2) • u := by
            dsimp [m]; rw [hw]; module
          obtain ⟨pm⟩ := hconn ⟨x₀, hx₀⟩ ⟨m, hm_X⟩
          obtain ⟨n, hn⟩ := hwalk_int pm (sa := 0) (sb := sw / 2) (by simp) hm_eq
          rcases hd with rfl | rfl
          · have h2 : (2 : ℝ) * (n : ℝ) = 1 := by linarith
            have : (2 : ℤ) * n = 1 := by exact_mod_cast h2
            omega
          · have h2 : (2 : ℝ) * (n : ℝ) = -1 := by linarith
            have : (2 : ℤ) * n = -1 := by exact_mod_cast h2
            omega
  · rcases hcond with h0 | ⟨hr1, hncol⟩
    · have hsub := enclosingERadius_eq_zero_iff_subsingleton.1 h0
      obtain ⟨x₀, hx₀⟩ := hX
      rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨x₀, hx₀⟩, fun v ↦ ?_⟩
      have hv_eq : v = ⟨x₀, hx₀⟩ := Subtype.ext (hsub v.2 hx₀)
      rw [hv_eq]
    · by_cases hbdd : Bornology.IsBounded X
      · exact (bounded_isClosed_convex_connected_and_ediam_lt_top hX hbdd hclosed hconv hr1 hncol).1
      · obtain ⟨p, hp_sub, hp_aff⟩ := not_collinear_exists_affineIndependent hncol
        obtain ⟨x₀, hx₀⟩ := hX
        rw [connected_iff_exists_forall_reachable]
        refine ⟨⟨x₀, hx₀⟩, fun v ↦ ?_⟩
        have hex_z : ∃ z ∈ X, 3 < dist x₀ z := by
          by_contra hno
          push Not at hno
          exact hbdd (isBounded_closedBall.subset fun x hx ↦ mem_closedBall'.2 (hno x hx))
        obtain ⟨z, hzX, hdz⟩ := hex_z
        let F : Set E := {x₀, v.1, p 0, p 1, p 2, z}
        have hF_sub : F ⊆ X := by
          rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hx₀
          · exact v.2
          · exact hp_sub (mem_range_self 0)
          · exact hp_sub (mem_range_self 1)
          · exact hp_sub (mem_range_self 2)
          · exact hzX
        let K : Set E := convexHull ℝ F
        have hK_sub : K ⊆ X := convexHull_min hF_sub hconv
        have hK_comp : IsCompact K := F.toFinite.isCompact.convexHull
        have hK_closed : IsClosed K := hK_comp.isClosed
        have hK_conv : Convex ℝ K := convex_convexHull ℝ F
        have hK_ne : K.Nonempty := ⟨x₀, subset_convexHull ℝ F (by simp [F])⟩
        have hK_ncol : ¬Collinear ℝ K := by
          intro hcol
          have hr_sub : range p ⊆ K := by
            rintro _ ⟨i, rfl⟩
            fin_cases i <;> exact subset_convexHull ℝ F (by simp [F])
          exact affineIndependent_iff_not_collinear.1 hp_aff (hcol.subset hr_sub)
        have hK_rad : 1 ≤ enclosingERadius K := by
          refine le_iInf fun w ↦ ?_
          have huK : x₀ ∈ K := subset_convexHull ℝ F (by simp [F])
          have hzK : z ∈ K := subset_convexHull ℝ F (by simp [F])
          have htri : dist x₀ z ≤ dist w x₀ + dist w z := by
            rw [_root_.dist_comm w x₀]
            exact dist_triangle x₀ w z
          have hmax : (3 / 2 : ℝ) ≤ max (dist w x₀) (dist w z) := by
            rcases le_total (dist w x₀) (dist w z) with hle | hle
            · rw [max_eq_right hle]; linarith
            · rw [max_eq_left hle]; linarith
          calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2) := ENNReal.one_le_ofReal.2 (by norm_num)
            _ ≤ max (edist w x₀) (edist w z) := by
                rw [edist_dist, edist_dist, ← ENNReal.ofReal_max]
                exact ENNReal.ofReal_le_ofReal hmax
            _ ≤ ⨆ x ∈ K, edist w x :=
                max_le (le_iSup_of_le x₀ (le_iSup_of_le huK le_rfl))
                  (le_iSup_of_le z (le_iSup_of_le hzK le_rfl))
        have hK_conn : ((unitDistGraph E).induce K).Connected :=
          (bounded_isClosed_convex_connected_and_ediam_lt_top
            hK_ne hK_comp.isBounded hK_closed hK_conv hK_rad hK_ncol).1
        exact unitDistInduce_reachable_of_isometry isometry_id hK_sub
          (hK_conn ⟨x₀, subset_convexHull ℝ F (by simp [F])⟩
            ⟨v.1, subset_convexHull ℝ F (by simp [F])⟩)

/-- **Theorem 4.3 (`\label{the:ConvexConnected}`, finite diameter for bounded sets)**: for any
bounded closed convex subset `X` of a finite-dimensional real inner product space `E` whose
induced unit-distance subgraph is connected, the extended graph diameter is finite
(`ediam < ⊤`). -/
theorem isClosed_convex_ediam_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E}
    (hbdd : Bornology.IsBounded X) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hconn : ((unitDistGraph E).induce X).Connected) :
    ((unitDistGraph E).induce X).ediam < ⊤ := by
  have hX_ne : X.Nonempty := nonempty_subtype.1 hconn.nonempty
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · refine lt_of_le_of_lt (ediam_le_of_edist_le (k := 0) fun u v ↦ ?_) (ENat.natCast_lt_top 0)
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp
  · have hcond := (isClosed_convex_connected_iff hX_ne hclosed hconv).1 hconn
    rcases hcond with h0 | ⟨hr_rad, hncol⟩
    · exfalso
      exact not_subsingleton_iff_nontrivial.2 hnt
        ((Set.subsingleton_coe X).2 (enclosingERadius_eq_zero_iff_subsingleton.1 h0))
    · exact (bounded_isClosed_convex_connected_and_ediam_lt_top hX_ne hbdd hclosed hconv
        hr_rad hncol).2

/-- **Corollary 4.4 (`\label{cor:ConvexNonClosedConnected}`)**: for a (not necessarily closed)
convex subset `X` of a finite-dimensional real inner product space `E`, the induced
unit-distance subgraph `(unitDistGraph E).induce X` is connected whenever either
`enclosingERadius X = 0` or `1 < enclosingERadius X` and `X` is not collinear. -/
theorem convex_connected_of_enclosingERadius_gt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Set E} (hX : X.Nonempty)
    (hconv : Convex ℝ X)
    (hcond : enclosingERadius X = 0 ∨ (1 < enclosingERadius X ∧ ¬Collinear ℝ X)) :
    ((unitDistGraph E).induce X).Connected := by
  rcases hcond with h0 | ⟨hr_gt1, hncol⟩
  · have hsub := enclosingERadius_eq_zero_iff_subsingleton.1 h0
    obtain ⟨x₀, hx₀⟩ := hX
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨x₀, hx₀⟩, fun v ↦ ?_⟩
    have hv_eq : v = ⟨x₀, hx₀⟩ := Subtype.ext (hsub v.2 hx₀)
    rw [hv_eq]
  · obtain ⟨p, hp_sub, hp_aff⟩ := not_collinear_exists_affineIndependent hncol
    have hex_fin : ∃ F : Set E, F.Finite ∧ F ⊆ X ∧ 1 < enclosingERadius F := by
      by_cases hbdd : Bornology.IsBounded X
      · obtain ⟨⟨C, r⟩, hmeb, _⟩ := existsUnique_isMinimalEnclosingBall hX hbdd
        rw [enclosingERadius_eq_ofReal_of_isMinimalEnclosingBall hmeb] at hr_gt1
        have hr1 : 1 < r := by
          by_contra hle
          push Not at hle
          exact not_le_of_gt hr_gt1 (ENNReal.ofReal_le_one.2 hle)
        have hcl_comp : IsCompact (closure X) := hbdd.isCompact_closure
        have hmeb_cl : IsMinimalEnclosingBall (closure X) C r :=
          isMinimalEnclosingBall_closure_iff.2 hmeb
        have hC_conv := isMinimalEnclosingBall_mem_convexHull_sphere_inter_of_isCompact
          hX.closure hcl_comp hmeb_cl
        obtain ⟨ι, _, z, w, hz_range, _, hw_pos, hw_sum, hz_sum⟩ :=
          eq_pos_convex_span_of_mem_convexHull hC_conv
        set δ : ℝ := (r - 1) / (2 * (r + 1))
        have hδ_pos : 0 < δ := div_pos (by linarith) (by linarith)
        have hex_x : ∀ i : ι, ∃ x ∈ X, dist x (z i) < δ := fun i ↦ by
          obtain ⟨x, hxX, hdx⟩ :=
            Metric.mem_closure_iff.1 (hz_range (mem_range_self i)).2 δ hδ_pos
          exact ⟨x, hxX, by rwa [_root_.dist_comm]⟩
        choose x hx_X hx_dist using hex_x
        refine ⟨range x, finite_range x, range_subset_iff.2 hx_X, ?_⟩
        by_contra hrad_le1
        push Not at hrad_le1
        have hF_bdd : Bornology.IsBounded (range x) := (finite_range x).isBounded
        have hF_ne : (range x).Nonempty := by
          rw [range_nonempty_iff_nonempty, ← Fintype.card_pos_iff]
          by_contra hemp
          have hcard0 : Fintype.card ι = 0 := by omega
          rw [Fintype.card_eq_zero_iff] at hcard0
          rw [Finset.sum_eq_zero (fun i _ ↦ (hcard0.false i).elim)] at hw_sum
          norm_num at hw_sum
        obtain ⟨⟨v, s⟩, hmeb_F, _⟩ := existsUnique_isMinimalEnclosingBall hF_ne hF_bdd
        rw [enclosingERadius_eq_ofReal_of_isMinimalEnclosingBall hmeb_F] at hrad_le1
        have hs_le1 : s ≤ 1 := ENNReal.ofReal_le_one.1 hrad_le1
        have hdist_vz : ∀ i : ι, dist v (z i) ≤ 1 + δ := fun i ↦ by
          have hd1 := hmeb_F.1.dist_le (mem_range_self i)
          have hd2 := (hx_dist i).le
          calc dist v (z i) ≤ dist v (x i) + dist (x i) (z i) := dist_triangle v (x i) (z i)
            _ ≤ s + δ := add_le_add hd1 hd2
            _ ≤ 1 + δ := by linarith
        have hsum_ge : r ^ 2 ≤ ∑ i : ι, w i * ‖z i - v‖ ^ 2 := by
          have hterm : ∀ i : ι, ‖z i - v‖ ^ 2 =
              r ^ 2 + 2 * ⟪z i - C, C - v⟫ + ‖C - v‖ ^ 2 := fun i ↦ by
            have hsplit : z i - v = (z i - C) + (C - v) := by abel
            have hzi_norm : ‖z i - C‖ = r := by
              have h := mem_sphere.1 (hz_range (mem_range_self i)).1
              rwa [dist_eq_norm] at h
            rw [hsplit, @norm_add_sq_real E, hzi_norm]
          simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
          have hcross : ∑ i : ι, w i * (2 * ⟪z i - C, C - v⟫) = 0 := by
            have hpull : ∑ i : ι, w i * (2 * ⟪z i - C, C - v⟫) =
                2 * ⟪∑ i : ι, w i • (z i - C), C - v⟫ := by
              rw [sum_inner, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_left]
              ring
            rw [hpull]
            have hzero : ∑ i : ι, w i • (z i - C) = 0 := by
              simp_rw [smul_sub, Finset.sum_sub_distrib, hz_sum, ← Finset.sum_smul, hw_sum,
                one_smul, sub_self]
            rw [hzero, inner_zero_left, mul_zero]
          linarith [sq_nonneg ‖C - v‖]
        have hsum_le : ∑ i : ι, w i * ‖z i - v‖ ^ 2 ≤ (1 + δ) ^ 2 := by
          calc ∑ i : ι, w i * ‖z i - v‖ ^ 2
              ≤ ∑ i : ι, w i * (1 + δ) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hd := hdist_vz i
                rw [_root_.dist_comm, dist_eq_norm] at hd
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hd 2) (hw_pos i).le
            _ = (1 + δ) ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
        have hr_le_1δ : r ≤ 1 + δ := by
          nlinarith [sq_nonneg (r - (1 + δ))]
        have hδ_lt : δ < (r - 1) / 2 := by
          dsimp [δ]
          rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
          nlinarith
        linarith
      · obtain ⟨y₀, hy₀⟩ := hX
        have hex_y₁ : ∃ y₁ ∈ X, 3 < dist y₀ y₁ := by
          by_contra hno
          push Not at hno
          exact hbdd (isBounded_closedBall.subset fun x hx ↦ mem_closedBall'.2 (hno x hx))
        obtain ⟨y₁, hy₁, hdy⟩ := hex_y₁
        refine ⟨{y₀, y₁}, by simp, ?_, ?_⟩
        · rintro x (rfl | rfl) <;> assumption
        · refine lt_of_lt_of_le (ENNReal.one_lt_ofReal.2 (by norm_num : (1 : ℝ) < 3 / 2))
            (le_iInf fun w ↦ ?_)
          have htri : dist y₀ y₁ ≤ dist w y₀ + dist w y₁ := by
            rw [_root_.dist_comm w y₀]
            exact dist_triangle y₀ w y₁
          have hmax : (3 / 2 : ℝ) ≤ max (dist w y₀) (dist w y₁) := by
            rcases le_total (dist w y₀) (dist w y₁) with hle | hle
            · rw [max_eq_right hle]; linarith
            · rw [max_eq_left hle]; linarith
          calc ENNReal.ofReal (3 / 2) ≤ max (edist w y₀) (edist w y₁) := by
                rw [edist_dist, edist_dist, ← ENNReal.ofReal_max]
                exact ENNReal.ofReal_le_ofReal hmax
            _ ≤ ⨆ x ∈ ({y₀, y₁} : Set E), edist w x :=
                max_le (le_iSup_of_le y₀ (le_iSup_of_le (by simp) le_rfl))
                  (le_iSup_of_le y₁ (le_iSup_of_le (by simp) le_rfl))
    obtain ⟨F, hF_fin, hF_sub, hF_rad⟩ := hex_fin
    obtain ⟨x₀, hx₀⟩ := hX
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨x₀, hx₀⟩, fun v ↦ ?_⟩
    let S₀ : Set E := {x₀, v.1, p 0, p 1, p 2} ∪ F
    have hS₀_fin : S₀.Finite := (by simp : ({x₀, v.1, p 0, p 1, p 2} : Set E).Finite).union hF_fin
    have hS₀_sub : S₀ ⊆ X := by
      refine union_subset ?_ hF_sub
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · exact hx₀
      · exact v.2
      · exact hp_sub (mem_range_self 0)
      · exact hp_sub (mem_range_self 1)
      · exact hp_sub (mem_range_self 2)
    let K : Set E := convexHull ℝ S₀
    have hK_sub : K ⊆ X := convexHull_min hS₀_sub hconv
    have hK_comp : IsCompact K := hS₀_fin.isCompact.convexHull
    have hK_closed : IsClosed K := hK_comp.isClosed
    have hK_conv : Convex ℝ K := convex_convexHull ℝ S₀
    have hK_ne : K.Nonempty := ⟨x₀, subset_convexHull ℝ S₀ (Or.inl (by simp))⟩
    have hK_ncol : ¬Collinear ℝ K := by
      intro hcol
      have hr_sub : range p ⊆ K := by
        rintro _ ⟨i, rfl⟩
        fin_cases i <;> exact subset_convexHull ℝ S₀ (Or.inl (by simp))
      exact affineIndependent_iff_not_collinear.1 hp_aff (hcol.subset hr_sub)
    have hK_rad : 1 ≤ enclosingERadius K :=
      hF_rad.le.trans (enclosingERadius_mono (subset_union_right.trans (subset_convexHull ℝ S₀)))
    have hK_conn : ((unitDistGraph E).induce K).Connected :=
      (bounded_isClosed_convex_connected_and_ediam_lt_top
        hK_ne hK_comp.isBounded hK_closed hK_conv hK_rad hK_ncol).1
    exact unitDistInduce_reachable_of_isometry isometry_id hK_sub
      (hK_conn ⟨x₀, subset_convexHull ℝ S₀ (Or.inl (by simp))⟩
        ⟨v.1, subset_convexHull ℝ S₀ (Or.inl (by simp))⟩)

end Papers.arxiv_2102_12815
