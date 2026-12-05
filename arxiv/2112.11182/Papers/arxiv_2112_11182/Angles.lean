module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Kellison, "A Machine-Checked Direct
   Proof of the Steiner-Lehmus Theorem", arXiv:2112.11182, https://arxiv.org/abs/2112.11182.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11182.Constructions

/-!
# Angle Inequalities, Exterior Angle Theorem, Angle Copying, and Euclid I.18 / I.25

This module proves the constructive theory of angle inequality (`angleLt`), Euclid I.16
(Exterior Angle Theorem), Euclid I.18 (`euclid_prop18`), the non-strict triangle inequality,
constructive angle copying onto any ray on a prescribed side, Euclid I.25 (`euclid_prop25`),
and the angle-sum inequality (`hp_angle_sum_lt4`), all constructively without classical choice.

## Main results

* `angleLt_irrefl`, `angleLt_trans`: strict order properties of angle inequality.
* `exterior_angle_lt`: Euclid I.16 exterior angle theorem.
* `euclid_prop18`: greater side subtends greater angle (`thm:E18`).
* `exists_angleCong_left`, `exists_angleCong_right`: constructive angle copying.
* `euclid_prop25`: hinge theorem converse (`thm:E25`).
* `hp_angle_sum_lt4`: angle-sum inequality (`lem:anglesumineq`).
-/

public section

namespace Papers.arxiv_2112_11182

universe u

variable {Point : Type u} [ConstructiveEuclideanPlane Point]

open ConstructiveGeoSpace ConstructiveEuclideanPlane

/-! ### Orientation Helpers Along Rays and Triangles -/

/-- Moving the second endpoint of `left x a b` along a ray from `b` preserves `left`. -/
theorem left_out_right_end {a a' b x : Point} (hx : left x a b) (hout : out b a a') :
    left x a' b := by
  have hx_ba : ptSegApart x a' b :=
    ptSegApart_swap₂₃ (ptSegApart_of_col_col (Or.inr hx) hout.2.1 (col_self₁₃ b a) (out_col hout))
  rcases hx_ba with h | h
  · exact h
  · exact False.elim (left_not_swap hx (geo_left_out b a' a x h (out_symm hout)))

/-- Moving both rays of `left a b c` along `out`-equivalent rays from `b` preserves `left`. -/
theorem left_of_out_both {a b c a' c' : Point}
    (h : left a b c) (ha : out b a a') (hc : out b c c') : left a' b c' :=
  left_convex b c' a a' (geo_left_out b c c' a h hc) (Or.inl ha)

/-- Moving both rays of `ptSegApart a b c` along `out`-equivalent rays from `b` preserves
`ptSegApart`. -/
theorem ptSegApart_of_out_both {a b c a' c' : Point}
    (h : ptSegApart a b c) (ha : out b a a') (hc : out b c c') : ptSegApart a' b c' := by
  rcases h with hl | hr
  · exact Or.inl (left_of_out_both hl ha hc)
  · exact Or.inr (left_cycle₂ (left_of_out_both (axU7 a c b hr) hc ha))

/-- Moving the two endpoints `a, c` in `left a b c` along rays from `b` to `a', c'` when
`sbet a' p c'` places `a` and `c` on opposite sides of line `bp`. -/
private theorem opposite_sides_of_sbet_rays {b a c a' c' p : Point}
    (hnc : ptSegApart a b c) (ha : out b a a') (hc : out b c c') (hs : sbet a' p c') :
    (left a b p ∧ left c p b) ∨ (left c b p ∧ left a p b) := by
  rcases hnc with hl | hr
  · have h' : left a' b c' := left_of_out_both hl ha hc
    have hp_bc' : left p b c' :=
      left_convex b c' a' p h' (Or.inr (out_symm (out_of_sbet (sbet_symm hs))))
    have hc'_pb : left c' p b := left_cycle₂ hp_bc'
    have ha'_bp : left a' b p :=
      strict_between_left_right p b p c' a' hc'_pb (col_self₁₃ p b) (sbet_symm hs)
    exact Or.inl ⟨left_convex b p a' a ha'_bp (Or.inl (out_symm ha)),
      left_convex p b c' c hc'_pb (Or.inr (out_symm hc))⟩
  · have h' : left c' b a' := left_of_out_both (axU7 a c b hr) hc ha
    have hp_ba' : left p b a' :=
      left_convex b a' c' p h' (Or.inr (out_symm (out_of_sbet hs)))
    have ha'_pb : left a' p b := left_cycle₂ hp_ba'
    have hc'_bp : left c' b p :=
      strict_between_left_right p b p a' c' ha'_pb (col_self₁₃ p b) hs
    exact Or.inr ⟨left_convex b p c' c hc'_bp (Or.inl (out_symm hc)),
      left_convex p b a' a ha'_pb (Or.inr (out_symm ha))⟩

/-- The vertex `b` of a non-collinear angle `a # bc` is apart from any point `p` on `ac`. -/
theorem ptApart_vertex_of_bet {a b c p : Point} (hnc : ptSegApart a b c) (hbet : bet a p c) :
    ptApart b p :=
  ptApart_of_ptSegApart_col (ptSegApart_cycle hnc) (col_cycle₂ hbet.1)

/-- If `a # bc` and `sbet a p c`, then `a # bp`. -/
theorem ptSegApart_sub_left {a b c p : Point} (hnc : ptSegApart a b c) (hs : sbet a p c) :
    ptSegApart a b p :=
  ptSegApart_swap₁₂ (ptSegApart_of_col_col (ptSegApart_cycle hnc) hs.2.1
    (col_self₂₃ c a) (col_cycle₂ hs.1.1))

/-- If `a # bc` and `sbet a p c`, then `c # bp`. -/
theorem ptSegApart_sub_right {a b c p : Point} (hnc : ptSegApart a b c) (hs : sbet a p c) :
    ptSegApart c b p :=
  ptSegApart_swap₁₂ (ptSegApart_of_col_col (ptSegApart_cycle hnc) (ptApart_symm hs.2.2)
    (col_self₁₃ c a) (col_cycle₂ hs.1.1))

/-- If `a # bc`, `sbet a p c`, and `sbet a' q c'` with `out b a a'` and `out b c c'`, then
`p` and `q` lie on the same side of `ba` (when collinear with `b`, `out b p q`). -/
private theorem out_of_interior_col {b a c a' c' p q : Point}
    (hnc : ptSegApart a b c) (ha : out b a a') (hc : out b c c')
    (hp : sbet a p c) (hq : sbet a' q c') (hcol : col b p q) : out b p q := by
  rcases hnc with hl | hr
  · have hc_ab : left c a b := left_cycle₂ hl
    have hp_ab : left p a b :=
      left_convex a b c p hc_ab (Or.inl (out_symm (out_of_sbet hp)))
    have h' : left c' a' b := left_cycle₂ (left_of_out_both hl ha hc)
    have hq_a'b : left q a' b :=
      left_convex a' b c' q h' (Or.inl (out_symm (out_of_sbet hq)))
    have hq_ab : left q a b := left_out_right_end hq_a'b (out_symm ha)
    exact out_of_left_col hp_ab hq_ab (col_self₂₃ a b) hcol
  · have hc_ba : left c b a := axU7 a c b hr
    have hp_ba : left p b a :=
      left_convex b a c p hc_ba (Or.inr (out_symm (out_of_sbet hp)))
    have h' : left c' b a' := left_of_out_both hc_ba hc ha
    have hq_ba' : left q b a' :=
      left_convex b a' c' q h' (Or.inr (out_symm (out_of_sbet hq)))
    have hq_ba : left q b a := geo_left_out b a' a q hq_ba' (out_symm ha)
    exact out_of_left_col hp_ba hq_ba (col_self₁₃ b a) hcol

/-! ### Preservation of Degeneracy Under Angle Congruence and Interior Ray Transport -/

/-- Angle congruence preserves zero angles (`out`). -/
theorem angleCong_out_of_out {a b c x y z : Point}
    (hang : angleCong a b c x y z) (hout : out b a c) : out y x z := by
  obtain ⟨u, hbau, hbcu⟩ := exists_common_upper_bound hout
  have hbu : ptApart b u := bet_ptApart_outer_of_left hbau hout.1
  have hu_ang : angleCong u b u x y z :=
    angleCong_trans (angleCong_of_out (out_symm (out_of_bet hbau hout.1))
      (out_symm (out_of_bet hbcu hout.2.1))) hang
  obtain ⟨x₁, hx₁_out, hyx₁⟩ := exists_out_cong (ptApart_symm hang.2.2.1) hbu
  obtain ⟨z₁, hz₁_out, hyz₁⟩ := exists_out_cong hang.2.2.2.1 hbu
  have hu_ang' : angleCong u b u x₁ y z₁ :=
    angleCong_trans hu_ang (angleCong_of_out hx₁_out hz₁_out)
  have hx₁z₁_null : segCong x₁ z₁ u u :=
    segCong_symm (angleCong_congr_seg hu_ang' (segCong_symm hyx₁) (segCong_symm hyz₁))
  have hx₁z₁_eq : ptEquiv x₁ z₁ := (ptEquiv_iff_segCong_null (c := u)).2 hx₁z₁_null
  exact out_trans hx₁_out (out_congr (ptEquiv_refl y) (ptEquiv_symm hx₁z₁_eq) (ptEquiv_refl z)
    (out_symm hz₁_out))

/-- Straight-angle rigidity: a point matching distances to `x₁` and `y` of an opposite ray point
`z₂` (`B(x₁, y, z₂)`, `x₁ # y`) is equivalent to `z₂`. -/
private theorem ptEquiv_of_bet_cong_dist {x₁ y z₁ z₂ : Point}
    (hx₁y : ptApart x₁ y) (hbet : bet x₁ y z₂)
    (hyz : segCong y z₁ y z₂) (hx₁z : segCong x₁ z₁ x₁ z₂) : ptEquiv z₁ z₂ := by
  intro hz₁z₂
  obtain ⟨m, hm_sbet, hzm⟩ := euclid_prop10 z₁ z₂ hz₁z₂
  have hcol_x₁ym : col x₁ y m :=
    axU11 x₁ y m z₁ z₂ hx₁z hyz (segCong_swap_left hzm) hz₁z₂
  have hcol_m_z₂_x₁ : col m z₂ x₁ :=
    col_trans₃ hx₁y hcol_x₁ym hbet.1 (col_self₁₃ x₁ y)
  have hcol_m_z₂_y : col m z₂ y :=
    col_trans₃ hx₁y hcol_x₁ym hbet.1 (col_self₂₃ x₁ y)
  have hcol_x₁yz₁ : col x₁ y z₁ :=
    col_trans₃ hm_sbet.2.2 hcol_m_z₂_x₁ hcol_m_z₂_y (col_cycle hm_sbet.1.1)
  refine collinear_cases x₁ y z₁ hcol_x₁yz₁ fun hc ↦ ?_
  rcases hc with h | h | h | hx₁y' | hx₁z₁' | hyz₁'
  · exact seg_unique_on_ray hx₁y h hbet hyz hz₁z₂
  · -- B(z₁, x₁, y) => `yz₁ ≥ z₁x₁`
    have hyz₁_ge : segGe y z₁ x₁ z₁ := segGe_symm_left (segGe_symm_right h.2.1)
    have hx₁z₂_gt_yz₂ : segGt x₁ z₂ y z₂ :=
      segGt_symm_left (segGt_symm_right (axU6 z₂ y x₁ (bet_symm hbet) (ptApart_symm hx₁y)))
    have hx₁z₂_gt_x₁z₁ : segGt x₁ z₂ x₁ z₁ :=
      axU4 x₁ z₂ y z₁ x₁ z₁ (segGt_of_cong_right hx₁z₂_gt_yz₂ (segCong_symm hyz)) hyz₁_ge
    exact ((segCong_iff_ge x₁ z₁ x₁ z₂).1 hx₁z).1 hx₁z₂_gt_x₁z₁
  · -- B(y, z₁, x₁)
    refine false_stable.by_cases (ptApart y z₂) (fun hyz₂_ap ↦ ?_) (fun hyz₂_eq ↦ ?_)
    · have hx₁z₂_gt : segGt x₁ z₂ x₁ y := axU6 x₁ y z₂ hbet hyz₂_ap
      have hx₁y_ge : segGe x₁ y x₁ z₁ := segGe_symm_left (segGe_symm_right h.2.2)
      exact ((segCong_iff_ge x₁ z₁ x₁ z₂).1 hx₁z).1 (axU4 x₁ z₂ x₁ y x₁ z₁ hx₁z₂_gt hx₁y_ge)
    · have hyz₁_eq : ptEquiv y z₁ :=
        (ptEquiv_iff_segCong_null (c := y)).2
          (segCong_trans hyz ((ptEquiv_iff_segCong_null (c := y)).1 hyz₂_eq))
      exact ptEquiv_trans (ptEquiv_symm hyz₁_eq) hyz₂_eq hz₁z₂
  · exact hx₁y' hx₁y
  · refine false_stable.by_cases (ptApart y z₂) (fun hyz₂_ap ↦ ?_) (fun hyz₂_eq ↦ ?_)
    · have hx₁z₂_gt : segGt x₁ z₂ x₁ z₁ :=
        segGt_of_cong_right (segGt_null_of_ptApart (bet_ptApart_outer_of_left hbet hx₁y))
          (segCong_symm ((ptEquiv_iff_segCong_null (c := x₁)).1 hx₁z₁'))
      exact ((segCong_iff_ge x₁ z₁ x₁ z₂).1 hx₁z).1 hx₁z₂_gt
    · have hyz₁_eq : ptEquiv y z₁ :=
        (ptEquiv_iff_segCong_null (c := y)).2
          (segCong_trans hyz ((ptEquiv_iff_segCong_null (c := y)).1 hyz₂_eq))
      exact ptEquiv_trans (ptEquiv_symm hyz₁_eq) hyz₂_eq hz₁z₂
  · have hyz₂_eq : ptEquiv y z₂ :=
      (ptEquiv_iff_segCong_null (c := y)).2
        (segCong_trans (segCong_symm hyz) ((ptEquiv_iff_segCong_null (c := y)).1 hyz₁'))
    exact ptEquiv_trans (ptEquiv_symm hyz₁') hyz₂_eq hz₁z₂

/-- Angle congruence preserves straight angles (`bet`). -/
theorem angleCong_bet_of_bet {a b c x y z : Point}
    (hang : angleCong a b c x y z) (hbet : bet a b c) : bet x y z := by
  have hba : ptApart b a := ptApart_symm hang.1
  have hbc : ptApart b c := hang.2.1
  have hyx : ptApart y x := ptApart_symm hang.2.2.1
  have hyz : ptApart y z := hang.2.2.2.1
  obtain ⟨x₁, hx₁_out, hyx₁⟩ := exists_out_cong hyx hba
  obtain ⟨z₁, hz₁_out, hyz₁⟩ := exists_out_cong hyz hbc
  have hang' : angleCong a b c x₁ y z₁ :=
    angleCong_trans hang (angleCong_of_out hx₁_out hz₁_out)
  have hx₁z₁ : segCong x₁ z₁ a c := segCong_symm (angleCong_congr_seg hang'
    (segCong_symm hyx₁) (segCong_symm hyz₁))
  have hx₁y : ptApart x₁ y := ptApart_symm hx₁_out.2.1
  obtain ⟨z₂, hx₁yz₂, hyz₂⟩ := geo_extend_exists x₁ y b c hx₁y
  have hx₁z₂ : segCong x₁ z₂ a c :=
    seg_add hx₁yz₂ hbet (segCong_swap_right (segCong_swap_left hyx₁)) hyz₂
  have hz₁z₂ : ptEquiv z₁ z₂ :=
    ptEquiv_of_bet_cong_dist hx₁y hx₁yz₂ (segCong_trans hyz₁ (segCong_symm hyz₂))
      (segCong_trans hx₁z₁ (segCong_symm hx₁z₂))
  have hx₁yz₁ : bet x₁ y z₁ := bet_congr (ptEquiv_refl x₁) (ptEquiv_refl y) (ptEquiv_symm hz₁z₂)
    hx₁yz₂
  refine (bet_stable x y z).not_and_not_elim hx₁_out.2.2 (fun hxx₁ ↦ ?_) (fun hx₁x ↦ ?_)
  · refine (bet_stable x y z).not_and_not_elim hz₁_out.2.2 (fun hzz₁ ↦ ?_) (fun hz₁z ↦ ?_)
    · exact axU9 x y z z₁ (bet_inner_trans_right (bet_symm hxx₁) hx₁yz₁) hzz₁
    · exact bet_outer_trans_left (bet_inner_trans_right (bet_symm hxx₁) hx₁yz₁) hz₁z hz₁_out.2.1
  · refine (bet_stable x y z).not_and_not_elim hz₁_out.2.2 (fun hzz₁ ↦ ?_) (fun hz₁z ↦ ?_)
    · exact axU9 x y z z₁ (bet_outer_trans_right (bet_symm hx₁x) hx₁yz₁ hx₁y) hzz₁
    · exact bet_outer_trans_left (bet_outer_trans_right (bet_symm hx₁x) hx₁yz₁ hx₁y) hz₁z
        hz₁_out.2.1

/-- If `a # bc` and `abc ≅_a xyz`, then `x # z`. -/
theorem ptApart_outer_of_angleCong_ptSegApart {a b c x y z : Point}
    (hnc : ptSegApart a b c) (hang : angleCong a b c x y z) : ptApart x z := by
  obtain ⟨a₁, ha₁_out, hba₁⟩ := exists_out_cong (ptApart_symm hang.1) (ptApart_symm hang.2.2.1)
  obtain ⟨c₁, hc₁_out, hbc₁⟩ := exists_out_cong hang.2.1 hang.2.2.2.1
  have hnc₁ : ptSegApart a₁ b c₁ := ptSegApart_of_out_both hnc ha₁_out hc₁_out
  have hang₁ : angleCong a₁ b c₁ x y z :=
    angleCong_trans (angleCong_symm (angleCong_of_out ha₁_out hc₁_out)) hang
  exact ptApart_of_segCong (ptSegApart_ptApart₁₃ hnc₁) (angleCong_congr_seg hang₁ hba₁ hbc₁)

/-- Transport a point `p` on segment `[a, c]` of an angle `∠abc` into a congruent angle `∠xyz`. -/
theorem transport_interior_point {a b c p x y z : Point}
    (hang : angleCong a b c x y z) (hac : ptApart a c) (hbet : bet a p c) :
    ∃ x' z' p' : Point,
      out y x x' ∧ out y z z' ∧ bet x' p' z' ∧
      segCong y x' b a ∧ segCong y z' b c ∧
      segCong x' p' a p ∧ segCong p' z' p c ∧ segCong y p' b p := by
  have hba : ptApart b a := ptApart_symm hang.1
  have hbc : ptApart b c := hang.2.1
  have hyx : ptApart y x := ptApart_symm hang.2.2.1
  have hyz : ptApart y z := hang.2.2.2.1
  obtain ⟨x', hx'_out, hyx'⟩ := exists_out_cong hyx hba
  obtain ⟨z', hz'_out, hyz'⟩ := exists_out_cong hyz hbc
  have hang' : angleCong a b c x' y z' :=
    angleCong_trans hang (angleCong_of_out hx'_out hz'_out)
  have hx'z' : segCong x' z' a c :=
    segCong_symm (angleCong_congr_seg hang' (segCong_symm hyx') (segCong_symm hyz'))
  have hx'z'_ap : ptApart x' z' := ptApart_of_segCong hac (segCong_symm hx'z')
  have hx'z'_ge : segGe x' z' a p := segGe_of_cong_left (segCong_symm hx'z') hbet.2.1
  obtain ⟨p', hp'_bet, hx'p'⟩ := exists_bet_cong hx'z'_ap hx'z'_ge
  have hp'z' : segCong p' z' p c := seg_sub hp'_bet hbet hx'p' hx'z'
  have hyp' : segCong y p' b p :=
    segCong_swap_right (segCong_swap_left
      (inner_five_segment hp'_bet hbet hx'p' hp'z'
        (segCong_swap_right (segCong_swap_left hyx'))
        (segCong_swap_right (segCong_swap_left hyz'))))
  exact ⟨x', z', p', hx'_out, hz'_out, hp'_bet, hyx', hyz', hx'p', hp'z', hyp'⟩

/-! ### Angle Inequality (`angleLt`) Properties -/

/-- Congruence substitution on the left of `angleLt`. -/
theorem angleLt_of_angleCong_left {a b c a' b' c' x y z : Point}
    (hc : angleCong a' b' c' a b c) (hlt : angleLt a b c x y z) :
    angleLt a' b' c' x y z := by
  obtain ⟨hnout, p, p', x', z', hang, hbp, hx', hz', hnbet, hbet, hpz⟩ := hlt
  exact ⟨hnout, p, p', x', z', angleCong_trans hc hang, hbp, hx', hz', hnbet, hbet, hpz⟩

/-- Congruence substitution on the right of `angleLt` for non-collinear target angles. -/
theorem angleLt_of_angleCong_right {a b c x y z x' y' z' : Point}
    (hlt : angleLt a b c x y z) (hc : angleCong x y z x' y' z') (hnc : ptSegApart x y z) :
    angleLt a b c x' y' z' := by
  obtain ⟨hnout, p, p', x₁, z₁, hang, hbp, hx₁, hz₁, hnbet, hbet, hpz⟩ := hlt
  have hnc₁ : ptSegApart x₁ y z₁ := ptSegApart_of_out_both hnc hx₁ hz₁
  have hyp' : ptApart y p' := ptApart_vertex_of_bet hnc₁ hbet
  have hx₁z₁ : ptApart x₁ z₁ := bet_ptApart_outer_of_right hbet hpz
  have hc₁ : angleCong x₁ y z₁ x' y' z' :=
    angleCong_trans (angleCong_symm (angleCong_of_out hx₁ hz₁)) hc
  obtain ⟨x₂, z₂, p₂, hx₂, hz₂, hp₂_bet, hyx₂, _, hx₂p₂, hp₂z₂, hyp₂⟩ :=
    transport_interior_point hc₁ hx₁z₁ hbet
  have hy'p₂ : ptApart y' p₂ := ptApart_of_segCong hyp' (segCong_symm hyp₂)
  have hp₂z₂_ap : ptApart p₂ z₂ := ptApart_of_segCong hpz (segCong_symm hp₂z₂)
  have hout_pp' : out y p p' := out_symm (out_of_bet hbp hyp')
  have hang_p' : angleCong a b c x₁ y p' :=
    angleCong_trans hang (angleCong_of_out hx₁ hout_pp')
  have hang_p₂ : angleCong x₁ y p' x₂ y' p₂ :=
    angleCong_of_cong (ptApart_symm hx₁.2.1) hyp' (ptApart_symm hx₂.2.1) hy'p₂
      (segCong_symm hyx₂) (segCong_symm hyp₂) (segCong_symm hx₂p₂)
  have hang_fin : angleCong a b c x' y' p₂ :=
    angleCong_trans hang_p' (angleCong_trans hang_p₂
      (angleCong_of_out (out_symm hx₂) (out_refl hy'p₂)))
  refine ⟨fun hout' ↦ hnout (angleCong_out_of_out (angleCong_symm hc) hout'),
    p₂, p₂, x₂, z₂, hang_fin, bet_self_right y' p₂, hx₂, hz₂, ?_, hp₂_bet, hp₂z₂_ap⟩
  intro hbet'
  exact hnbet (angleCong_bet_of_bet (angleCong_trans (angleCong_symm hang_fin) hang) hbet')

/-- Irreflexivity of strict angle inequality (`¬ (abc <_a abc)`). -/
theorem angleLt_irrefl {a b c : Point} (hlt : angleLt a b c a b c) : False := by
  obtain ⟨hnout, p, p', x', z', hang, hbp, hx', hz', hnbet, hbet, hpz⟩ := hlt
  refine false_stable.by_cases (col a b c) (fun hcol ↦ ?_) (fun hncol ↦ ?_)
  · refine collinear_cases a b c hcol fun hc ↦ ?_
    rcases hc with h | h | h | hab | hac | hbc
    · exact hnbet (angleCong_bet_of_bet hang h)
    · exact hnout ⟨ptApart_symm hang.1, hang.2.1, fun ⟨h1, _⟩ ↦ h1 (bet_symm h)⟩
    · exact hnout ⟨ptApart_symm hang.1, hang.2.1, fun ⟨_, h2⟩ ↦ h2 h⟩
    · exact hab hang.1
    · exact hnout (out_congr (ptEquiv_refl b) (ptEquiv_refl a) hac (out_refl (ptApart_symm hang.1)))
    · exact hbc hang.2.1
  · refine false_stable.dne_elim hncol fun hnc ↦ ?_
    have hnc' : ptSegApart x' b z' := ptSegApart_of_out_both hnc hx' hz'
    have hbp' : ptApart b p' := ptApart_vertex_of_bet hnc' hbet
    have hout_pp' : out b p' p := out_of_bet hbp hbp'
    refine false_stable.by_cases (ptApart x' p') (fun hx'p' ↦ ?_) (fun hx'p'_eq ↦ ?_)
    · have hsbet : sbet x' p' z' := ⟨hbet, hx'p', hpz⟩
      have hang_rev : angleCong c b a p b a := angleCong_comm_left (angleCong_comm_right hang)
      have hout_cp : out b c p := by
        rcases hnc' with hx'bz' | hx'z'b
        · have hz'_left : left z' x' b := left_cycle₂ hx'bz'
          have hp'_left : left p' x' b :=
            left_convex x' b z' p' hz'_left (Or.inl (out_symm (out_of_sbet hsbet)))
          have hp_left : left p x' b := left_convex x' b p' p hp'_left (Or.inr hout_pp')
          have hc_left : left c x' b := left_convex x' b z' c hz'_left (Or.inr (out_symm hz'))
          exact same_side_out_of_angleCong_right (left_out_right_end hc_left (out_symm hx'))
            (left_out_right_end hp_left (out_symm hx')) hang_rev
        · have hz'_left : left z' b x' := axU7 x' z' b hx'z'b
          have hp'_left : left p' b x' :=
            left_convex b x' z' p' hz'_left (Or.inr (out_symm (out_of_sbet hsbet)))
          have hp_left : left p b x' := left_convex b x' p' p hp'_left (Or.inl hout_pp')
          have hc_left : left c b x' := left_convex b x' z' c hz'_left (Or.inl (out_symm hz'))
          exact same_side_out_of_angleCong (geo_left_out b x' a c hc_left (out_symm hx'))
            (geo_left_out b x' a p hp_left (out_symm hx')) hang_rev
      have hout_z'p' : out b z' p' :=
        out_trans (out_symm hz') (out_trans hout_cp (out_symm hout_pp'))
      have hp'z'_eq : ptEquiv p' z' :=
        geo_intersection_unicity b z' x' z' p' z'
          (fun h ↦ h (ptSegApart_cycle hnc')) (bet_ptApart_outer_of_right hbet hpz)
          (out_col hout_z'p') (col_self₂₃ b z')
          (col_swap₂₃ hbet.1) (col_self₂₃ x' z')
      exact hp'z'_eq hpz
    · have hout_ap : out b a p :=
        out_trans hx' (out_congr (ptEquiv_refl b) (ptEquiv_symm hx'p'_eq) (ptEquiv_refl p) hout_pp')
      exact hnout (angleCong_out_of_out (angleCong_symm hang) hout_ap)

/-- Strict interior witness characterization: if `a # bc` and `sbet a p c`, then `abp <_a abc`. -/
theorem angleLt_of_sbet {a b c p : Point}
    (hnc : ptSegApart a b c) (hsbet : sbet a p c) : angleLt a b p a b c := by
  have hba : ptApart b a := ptApart_symm (ptSegApart_ptApart₁₂ hnc)
  have hbc : ptApart b c := ptSegApart_ptApart₂₃ hnc
  have hbp : ptApart b p := ptApart_vertex_of_bet hnc hsbet.1
  have hnout : ¬out b a c := fun hout ↦ out_col hout (ptSegApart_swap₁₂ hnc)
  refine ⟨hnout, p, p, a, c, angleCong_refl (ptApart_symm hba) hbp,
    bet_self_right b p, out_refl hba, out_refl hbc, ?_, hsbet.1, hsbet.2.2⟩
  intro hbet_abp
  exact col_trans hsbet.2.1 (col_swap₂₃ hbet_abp.1) hsbet.1.1 hnc

/-- Transitivity of `angleLt` on non-collinear angles (`main.tex:265`). -/
theorem angleLt_trans {a b c d e f x y z : Point}
    (h1 : angleLt a b c d e f) (h2 : angleLt d e f x y z)
    (hnc_a : ptSegApart a b c) (hnc_d : ptSegApart d e f) (hnc_x : ptSegApart x y z) :
    angleLt a b c x y z := by
  obtain ⟨_, q, q', x₁, z₁, hdef_q, hyq'q, hx₁, hz₁, _, hbet_x₁q'z₁, hq'z₁⟩ := h2
  obtain ⟨_, r, r', d₁, f₁, habc_r, her'r, hd₁, hf₁, _, hbet_d₁r'f₁, hr'f₁⟩ := h1
  have hnc_x₁ : ptSegApart x₁ y z₁ := ptSegApart_of_out_both hnc_x hx₁ hz₁
  have hnc_d₁ : ptSegApart d₁ e f₁ := ptSegApart_of_out_both hnc_d hd₁ hf₁
  have hyq' : ptApart y q' := ptApart_vertex_of_bet hnc_x₁ hbet_x₁q'z₁
  have her' : ptApart e r' := ptApart_vertex_of_bet hnc_d₁ hbet_d₁r'f₁
  have hd₁f₁_ap : ptApart d₁ f₁ := ptSegApart_ptApart₁₃ hnc_d₁
  have hdef_x₁q' : angleCong d₁ e f₁ x₁ y q' :=
    angleCong_trans (angleCong_symm (angleCong_of_out hd₁ hf₁))
      (angleCong_trans hdef_q (angleCong_of_out hx₁ (out_symm (out_of_bet hyq'q hyq'))))
  obtain ⟨x₂, q₂, p₂, hx₂, hq₂, hp₂_bet, hyx₂, _, hx₂p₂, hp₂q₂, hyp₂⟩ :=
    transport_interior_point hdef_x₁q' hd₁f₁_ap hbet_d₁r'f₁
  have hyp₂_ap : ptApart y p₂ := ptApart_of_segCong her' (segCong_symm hyp₂)
  have hp₂q₂_ap : ptApart p₂ q₂ := ptApart_of_segCong hr'f₁ (segCong_symm hp₂q₂)
  have hang_r' : angleCong a b c d₁ e r' :=
    angleCong_trans habc_r (angleCong_of_out hd₁ (out_symm (out_of_bet her'r her')))
  have hd₁r'_ap : ptApart d₁ r' := ptApart_outer_of_angleCong_ptSegApart hnc_a hang_r'
  have hx₂p₂_ap : ptApart x₂ p₂ := ptApart_of_segCong hd₁r'_ap (segCong_symm hx₂p₂)
  have hsbet_p₂ : sbet x₂ p₂ q₂ := ⟨hp₂_bet, hx₂p₂_ap, hp₂q₂_ap⟩
  have hx₁q'_ap : ptApart x₁ q' := ptApart_outer_of_angleCong_ptSegApart hnc_d₁ hdef_x₁q'
  have hsbet_q' : sbet x₁ q' z₁ := ⟨hbet_x₁q'z₁, hx₁q'_ap, hq'z₁⟩
  have hnc_x₁yq' : ptSegApart x₁ y q' := ptSegApart_sub_left hnc_x₁ hsbet_q'
  have hx₁_q'_opp := opposite_sides_of_sbet_rays hnc_x₁yq' hx₂ hq₂ hsbet_p₂
  obtain ⟨p', hp'_col, hp'_sbet⟩ : ∃ p' : Point, col y p₂ p' ∧ sbet x₁ p' q' := by
    rcases hx₁_q'_opp with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact exists_col_sbet_of_opposite_sides hl hr
    · obtain ⟨p', hc, hs⟩ := exists_col_sbet_of_opposite_sides hl hr
      exact ⟨p', hc, sbet_symm hs⟩
  have hp'_z₁ : sbet x₁ p' z₁ := sbet_of_sbet_bet hp'_sbet hbet_x₁q'z₁
  have hout_p₂p' : out y p₂ p' :=
    out_symm (out_of_interior_col hnc_x₁yq' hx₂ hq₂ hp'_sbet hsbet_p₂ (col_swap₂₃ hp'_col))
  have hang_fin : angleCong a b c x y p' :=
    angleCong_trans hang_r'
      (angleCong_trans (angleCong_of_cong (ptApart_symm hd₁.2.1) her'
        (ptApart_symm hx₂.2.1) hyp₂_ap (segCong_symm hyx₂) (segCong_symm hyp₂)
        (segCong_symm hx₂p₂))
        (angleCong_of_out (out_symm (out_trans hx₁ hx₂)) hout_p₂p'))
  have hnout_xyz : ¬out y x z := fun hout ↦ out_col hout (ptSegApart_swap₁₂ hnc_x)
  refine ⟨hnout_xyz, p', p', x₁, z₁, hang_fin, bet_self_right y p', hx₁, hz₁, ?_,
    hp'_z₁.1, hp'_z₁.2.2⟩
  intro hbet_xyp'
  have hcol_yx₁p' : col y x₁ p' :=
    col_trans (ptApart_symm hang_fin.2.2.1) (out_col hx₁) (col_swap₁₂ hbet_xyp'.1)
  have hcol_x₁yz₁ : col x₁ y z₁ :=
    col_trans hp'_z₁.2.1 (col_cycle hcol_yx₁p') hp'_z₁.1.1
  exact hcol_x₁yz₁ hnc_x₁

/-! ### Euclid I.16 (Exterior Angle Theorem) and Euclid I.18 (`thm:E18`) -/

/-- Helper for Euclid I.16 under a fixed orientation `left b d c`. -/
private theorem exterior_angle_lt_left {a b c d : Point}
    (hsbet : sbet a d c) (hleft : left b d c) : angleLt b c d a d b := by
  have hbd : ptApart b d := left_ptApart₁₂ hleft
  have hdc : ptApart d c := left_ptApart₂₃ hleft
  obtain ⟨f, hbdf, _⟩ := exists_sbet_cong_extend hbd hbd
  obtain ⟨m, hcmd, hcm_md⟩ := euclid_prop10 c d (ptApart_symm hdc)
  have hbm : ptApart b m :=
    ptApart_of_ptSegApart_col (Or.inl hleft) (col_swap₁₂ (col_swap₂₃ hcmd.1.1))
  obtain ⟨e, hbme, hme_bm⟩ := exists_sbet_cong_extend hbm hbm
  have hvert_m : angleCong b m c e m d := vert_angles_congruent b m c e d hbme hcmd
  have hbc : ptApart b c := left_ptApart₁₃ hleft
  have hbdm : left b d m := geo_left_out d c m b hleft (out_symm (out_of_sbet (sbet_symm hcmd)))
  have hebd : left e b d := left_convex b d m e (left_cycle₂ hbdm) (Or.inl (out_of_sbet hbme))
  have hed : ptApart e d := left_ptApart₁₃ hebd
  have hsas := euclid_prop4 b m c e m d hbm hbc (ptApart_symm hcmd.2.1)
    (ptApart_symm hbme.2.2) hed hcmd.2.2
    (segCong_swap_right (segCong_symm hme_bm)) (segCong_swap_left hcm_md) hvert_m
  have hbcd_cde : angleCong b c d c d e :=
    angleCong_trans (angleCong_of_out (out_refl (ptApart_symm hbc)) (out_symm (out_of_sbet hcmd)))
      (angleCong_trans (angleCong_comm_left hsas.2.2)
        (angleCong_of_out (out_of_sbet (sbet_symm hcmd)) (out_refl (ptApart_symm hed))))
  have hbde : left b d e := axU7 e b d hebd
  have hmde : left m d e :=
    left_convex d e b m hbde (Or.inr (out_symm (out_of_sbet (sbet_symm hbme))))
  have hcde : left c d e := left_convex d e m c hmde (Or.inl (out_of_sbet (sbet_symm hcmd)))
  have hfed : left f e d := strict_between_left_right d e d b f hbde (col_self₁₃ d e) hbdf
  obtain ⟨p', hp'_de, hp'_cf⟩ := exists_col_sbet_of_opposite_sides hcde hfed
  have hfcd : left f c d := strict_between_left_right d c d b f hleft (col_self₁₃ d c) hbdf
  have hecd : left e c d :=
    strict_between_left_right d c m b e hleft (col_swap₁₂ (col_swap₂₃ hcmd.1.1)) hbme
  have hp'cd : left p' c d :=
    left_convex c d f p' hfcd (Or.inl (out_symm (out_of_sbet hp'_cf)))
  have hout_ep' : out d e p' := out_of_left_col hecd hp'cd (col_self₂₃ c d) hp'_de
  have hbcd_cdp' : angleCong b c d c d p' :=
    angleCong_trans hbcd_cde (angleCong_of_out (out_refl hdc) hout_ep')
  have hlt_cdf : angleLt b c d c d f := by
    refine ⟨fun hout ↦ out_col hout (Or.inr (left_cycle₂ hfcd)),
      p', p', c, f, hbcd_cdp', bet_self_right d p', out_refl hdc, out_refl hbdf.2.2, ?_,
      hp'_cf.1, hp'_cf.2.2⟩
    intro hbet_cdp'
    exact col_cycle₂ hbet_cdp'.1 (Or.inl hp'cd)
  have hvert_d : angleCong c d f a d b :=
    vert_angles_congruent c d f a b (sbet_symm hsbet) (sbet_symm hbdf)
  exact angleLt_of_angleCong_right hlt_cdf hvert_d (Or.inl (axU7 f c d hfcd))

/-- Euclid I.16 (Exterior Angle Theorem): an exterior angle of a triangle is strictly greater
than a remote interior angle. -/
theorem exterior_angle_lt {a b c d : Point}
    (hsbet : sbet a d c) (hnc : ptSegApart b d c) : angleLt b c d a d b := by
  rcases hnc with hl | hr
  · exact exterior_angle_lt_left hsbet hl
  · have hbd : ptApart b d := left_ptApart₁₃ hr
    have hdc : ptApart d c := ptApart_symm (left_ptApart₂₃ hr)
    obtain ⟨f, hbdf, _⟩ := exists_sbet_cong_extend hbd hbd
    obtain ⟨m, hcmd, hcm_md⟩ := euclid_prop10 c d (ptApart_symm hdc)
    have hbm : ptApart b m :=
      ptApart_of_ptSegApart_col (Or.inr hr) (col_swap₁₂ (col_swap₂₃ hcmd.1.1))
    obtain ⟨e, hbme, hme_bm⟩ := exists_sbet_cong_extend hbm hbm
    have hvert_m : angleCong b m c e m d := vert_angles_congruent b m c e d hbme hcmd
    have hbc : ptApart b c := left_ptApart₁₂ hr
    have hbm_d : left b m d := left_out_right_end hr (out_symm (out_of_sbet (sbet_symm hcmd)))
    have hedb : left e d b := left_convex d b m e (axU7 b m d hbm_d) (Or.inr (out_of_sbet hbme))
    have hbed : left b e d := left_cycle₂ hedb
    have hed : ptApart e d := left_ptApart₁₂ hedb
    have hsas := euclid_prop4 b m c e m d hbm hbc (ptApart_symm hcmd.2.1)
      (ptApart_symm hbme.2.2) hed hcmd.2.2
      (segCong_swap_right (segCong_symm hme_bm)) (segCong_swap_left hcm_md) hvert_m
    have hbcd_cde : angleCong b c d c d e :=
      angleCong_trans (angleCong_of_out (out_refl (ptApart_symm hbc)) (out_symm (out_of_sbet hcmd)))
        (angleCong_trans (angleCong_comm_left hsas.2.2)
          (angleCong_of_out (out_of_sbet (sbet_symm hcmd)) (out_refl (ptApart_symm hed))))
    have hmed : left m e d :=
      left_convex e d b m hbed (Or.inl (out_symm (out_of_sbet (sbet_symm hbme))))
    have hced : left c e d := left_convex e d m c hmed (Or.inr (out_of_sbet (sbet_symm hcmd)))
    have hfde : left f d e := strict_between_left_right e d d b f hbed (col_self₂₃ e d) hbdf
    obtain ⟨p', hp'_de, hp'_fc⟩ := exists_col_sbet_of_opposite_sides hfde hced
    have hfdc : left f d c := strict_between_left_right c d d b f hr (col_self₂₃ c d) hbdf
    have hedc : left e d c :=
      strict_between_left_right c d m b e hr (col_swap₂₃ hcmd.1.1) hbme
    have hp'dc : left p' d c :=
      left_convex d c f p' hfdc (Or.inr (out_symm (out_of_sbet (sbet_symm hp'_fc))))
    have hout_ep' : out d e p' := out_of_left_col hedc hp'dc (col_self₁₃ d c) hp'_de
    have hbcd_cdp' : angleCong b c d c d p' :=
      angleCong_trans hbcd_cde (angleCong_of_out (out_refl hdc) hout_ep')
    have hlt_cdf : angleLt b c d c d f := by
      refine ⟨fun hout ↦ out_col hout (Or.inl (axU7 f d c hfdc)),
        p', p', c, f, hbcd_cdp', bet_self_right d p', out_refl hdc, out_refl hbdf.2.2, ?_,
        (sbet_symm hp'_fc).1, (sbet_symm hp'_fc).2.2⟩
      intro hbet_cdp'
      exact col_swap₁₃ hbet_cdp'.1 (Or.inl hp'dc)
    have hvert_d : angleCong c d f a d b :=
      vert_angles_congruent c d f a b (sbet_symm hsbet) (sbet_symm hbdf)
    exact angleLt_of_angleCong_right hlt_cdf hvert_d (Or.inr (left_cycle₂ hfdc))

/-- Theorem `Euclid-Prop18` (`main.tex`, `thm:E18`):
in any triangle, the angle opposite the greater side is greater. -/
theorem euclid_prop18 (a b c : Point) (hnc : ptSegApart a b c) (hgt : segGt a c a b) :
    angleLt b c a a b c := by
  have hab : ptApart a b := ptSegApart_ptApart₁₂ hnc
  obtain ⟨d, hadc, had_ab⟩ := exists_sbet_cong hab hgt
  have hnc_abd : ptSegApart a b d := ptSegApart_sub_left hnc hadc
  have hnc_bdc : ptSegApart b d c :=
    ptSegApart_cycle (ptSegApart_sub_right hnc hadc)
  obtain ⟨x, habx, _⟩ := exists_sbet_cong_extend hab hab
  obtain ⟨y, hady, _⟩ := exists_sbet_cong_extend hadc.2.1 hadc.2.1
  have hiso : angleCong a b d a d b :=
    (euclid_prop5 a b d x y (segCong_symm had_ab) hnc_abd habx hady).1
  have hext : angleLt b c d a d b := exterior_angle_lt hadc hnc_bdc
  have h1 : angleLt b c a a b d :=
    angleLt_of_angleCong_right
      (angleLt_of_angleCong_left (angleCong_of_out
        (out_refl (ptApart_symm (ptSegApart_ptApart₂₃ hnc)))
        (out_symm (out_of_sbet (sbet_symm hadc)))) hext)
      (angleCong_symm hiso) (ptSegApart_swap₂₃ hnc_abd)
  have h2 : angleLt a b d a b c := angleLt_of_sbet hnc hadc
  exact angleLt_trans h1 h2 (ptSegApart_cycle hnc) hnc_abd hnc

/-! ### Non-Strict Triangle Inequality, Isosceles Median Bound, and Constructive Angle Copying -/

/-- Non-strict triangle inequality: `B(a, c, d)` and `cd ≅ cb` imply `ad ≥ ab`. -/
theorem triangle_ineq_ge {a b c d : Point}
    (hbet : bet a c d) (hcd : segCong c d c b) : segGe a d a b := by
  intro hgt
  refine false_stable.by_cases (col a b c) (fun hcol ↦ ?_) (fun hncol ↦ ?_)
  · refine collinear_cases a b c hcol fun hc ↦ ?_
    rcases hc with h | h | h | hab | hac | hbc
    · exact segGe_trans hbet.2.1 h.2.1 hgt
    · exact segGe_trans hbet.2.2 (segGe_of_cong_left (segCong_symm hcd) h.2.2) hgt
    · have heq : segCong a d a b := seg_add hbet (bet_symm h) (segCong_refl a c) hcd
      exact ((segCong_iff_ge a d a b).1 heq).1 hgt
    · exact axU1 a a d (segGt_of_cong_left ((ptEquiv_iff_segCong_null (c := a)).1 hab) hgt)
    · have had_cb : segCong a d c b := segCong_trans (segCong_of_ptEquiv_left hac) hcd
      have hab_cb : segCong a b c b := segCong_of_ptEquiv_left hac
      exact ((segCong_iff_ge a d a b).1 (segCong_trans had_cb (segCong_symm hab_cb))).1 hgt
    · have hcd_null : ptEquiv c d :=
        (ptEquiv_iff_segCong_null (c := c)).2
          (segCong_trans hcd ((ptEquiv_iff_segCong_null (c := c)).1 (ptEquiv_symm hbc)))
      have had_ab : segCong a d a b :=
        segCong_trans (segCong_of_ptEquiv (ptEquiv_refl a) (ptEquiv_symm hcd_null))
          (segCong_of_ptEquiv (ptEquiv_refl a) (ptEquiv_symm hbc))
      exact ((segCong_iff_ge a d a b).1 had_ab).1 hgt
  · refine false_stable.dne_elim hncol fun hnc ↦ ?_
    have hac : ptApart a c := ptSegApart_ptApart₁₃ hnc
    have hcb : ptApart c b := ptApart_symm (ptSegApart_ptApart₂₃ hnc)
    have hcd_ap : ptApart c d := ptApart_of_segCong hcb (segCong_symm hcd)
    have hsbet : sbet a c d := ⟨hbet, hac, hcd_ap⟩
    have hnc_abd : ptSegApart a b d :=
      ptSegApart_swap₁₂ (ptSegApart_replace_right (ptSegApart_swap₁₂ hnc)
        (sbet_ptApart_outer hsbet) hbet.1)
    have hnc_cbd : ptSegApart c b d :=
      ptSegApart_swap₁₂ (ptSegApart_of_col_col (ptSegApart_swap₁₂ hnc) hcd_ap
        (col_self₂₃ a c) hbet.1)
    -- `ab > ad` in `△adb` implies `∠dba <_a ∠adb`, i.e., `∠abd <_a ∠adb`.
    have hlt1 : angleLt a b d a d b :=
      angleLt_of_angleCong_left (angleCong_symm_rays (ptSegApart_ptApart₁₂ hnc_abd)
        (ptSegApart_ptApart₂₃ hnc_abd))
        (euclid_prop18 a d b (ptSegApart_swap₂₃ hnc_abd) hgt)
    obtain ⟨u, hcbu, _⟩ := exists_sbet_cong_extend hcb hcb
    obtain ⟨v, hcdv, _⟩ := exists_sbet_cong_extend hcd_ap hcd_ap
    have hiso : angleCong c b d c d b :=
      (euclid_prop5 c b d u v (segCong_symm hcd) hnc_cbd hcbu hcdv).1
    have hadb_cbd : angleCong a d b c b d :=
      angleCong_trans (angleCong_of_out (out_symm (out_of_sbet (sbet_symm hsbet)))
        (out_refl (ptApart_symm (ptSegApart_ptApart₂₃ hnc_abd)))) (angleCong_symm hiso)
    have hlt_cbd_abd : angleLt c b d a b d :=
      angleLt_of_angleCong_left (angleCong_symm_rays hcb
        (ptSegApart_ptApart₂₃ hnc_abd))
        (angleLt_of_angleCong_right
          (angleLt_of_sbet (ptSegApart_swap₁₃ hnc_abd) (sbet_symm hsbet))
          (angleCong_symm_rays (ptApart_symm (ptSegApart_ptApart₂₃ hnc_abd))
            (ptApart_symm (ptSegApart_ptApart₁₂ hnc_abd)))
          (ptSegApart_swap₁₃ hnc_abd))
    have hlt2 : angleLt a d b a b d := angleLt_of_angleCong_left hadb_cbd hlt_cbd_abd
    exact angleLt_irrefl (angleLt_trans hlt1 hlt2 hnc_abd (ptSegApart_swap₂₃ hnc_abd) hnc_abd)

/-- Any point `x` on the base `bc` of an isosceles triangle (`ab ≅ ac`) satisfies `ab ≥ ax`. -/
theorem segGe_of_bet_isosceles {a b c x : Point}
    (hbet : bet b x c) (hiso : segCong a b a c) : segGe a b a x := by
  intro hgt
  refine false_stable.by_cases (col a b c) (fun hcol ↦ ?_) (fun hncol ↦ ?_)
  · refine collinear_cases a b c hcol fun hc ↦ ?_
    rcases hc with h | h | h | hab | hac | hbc
    · have hbc_eq : ptEquiv b c := fun hbc_ap ↦
        ((segCong_iff_ge a b a c).1 hiso).1 (axU6 a b c h hbc_ap)
      have hbx_eq : ptEquiv b x :=
        bet_same_outer (bet_congr (ptEquiv_refl b) (ptEquiv_refl x) (ptEquiv_symm hbc_eq) hbet)
      exact ((segCong_iff_ge a b a x).1 (segCong_of_ptEquiv (ptEquiv_refl a) hbx_eq)).1 hgt
    · refine collinear_cases a x b
        (col_swap₂₃ (col_of_col_bet (col_cycle h.1) hbet)) fun hx ↦ ?_
      rcases hx with hx1 | hx2 | hx3 | hax | hab' | hxb
      · exact hx1.2.1 hgt
      · have haxc : bet a x c := bet_inner_trans_right hx2 hbet
        exact segGe_of_cong_left (segCong_symm hiso) haxc.2.1 hgt
      · refine false_stable.by_cases (ptApart b a) (fun hba_ap ↦ ?_) (fun hba_eq ↦ ?_)
        · have hxbc : bet x b c := bet_outer_trans_left hx3 (bet_symm h) hba_ap
          have hbx_eq : ptEquiv b x := bet_antisymm hbet hxbc
          exact ((segCong_iff_ge a b a x).1 (segCong_of_ptEquiv (ptEquiv_refl a) hbx_eq)).1 hgt
        · have hac_eq : ptEquiv a c :=
            (ptEquiv_iff_segCong_null (c := a)).2
              (segCong_trans (segCong_symm hiso)
                ((ptEquiv_iff_segCong_null (c := a)).1 (ptEquiv_symm hba_eq)))
          have hbc_eq : ptEquiv b c := ptEquiv_trans hba_eq hac_eq
          have hbx_eq : ptEquiv b x :=
            bet_same_outer (bet_congr (ptEquiv_refl b) (ptEquiv_refl x) (ptEquiv_symm hbc_eq) hbet)
          exact ((segCong_iff_ge a b a x).1 (segCong_of_ptEquiv (ptEquiv_refl a) hbx_eq)).1 hgt
      · exact axU1 a a b (segGt_of_cong_left ((ptEquiv_iff_segCong_null (c := a)).1 hax) hgt)
      · have hac_eq : ptEquiv a c :=
          (ptEquiv_iff_segCong_null (c := a)).2
            (segCong_trans (segCong_symm hiso) ((ptEquiv_iff_segCong_null (c := a)).1 hab'))
        have hbc_eq : ptEquiv b c := ptEquiv_trans (ptEquiv_symm hab') hac_eq
        have hbx_eq : ptEquiv b x :=
          bet_same_outer (bet_congr (ptEquiv_refl b) (ptEquiv_refl x) (ptEquiv_symm hbc_eq) hbet)
        exact ((segCong_iff_ge a b a x).1 (segCong_of_ptEquiv (ptEquiv_refl a) hbx_eq)).1 hgt
      · exact ((segCong_iff_ge a b a x).1 (segCong_of_ptEquiv (ptEquiv_refl a)
          (ptEquiv_symm hxb))).1 hgt
    · have hbc_eq : ptEquiv b c := fun hbc_ap ↦
        ((segCong_iff_ge a b a c).1 hiso).2 (axU6 a c b (bet_symm h) (ptApart_symm hbc_ap))
      have hbx_eq : ptEquiv b x :=
        bet_same_outer (bet_congr (ptEquiv_refl b) (ptEquiv_refl x) (ptEquiv_symm hbc_eq) hbet)
      exact ((segCong_iff_ge a b a x).1 (segCong_of_ptEquiv (ptEquiv_refl a) hbx_eq)).1 hgt
    · have hac_eq : ptEquiv a c :=
        (ptEquiv_iff_segCong_null (c := a)).2
          (segCong_trans (segCong_symm hiso) ((ptEquiv_iff_segCong_null (c := a)).1 hab))
      have hbc_eq : ptEquiv b c := ptEquiv_trans (ptEquiv_symm hab) hac_eq
      have hbx_eq : ptEquiv b x :=
        bet_same_outer (bet_congr (ptEquiv_refl b) (ptEquiv_refl x) (ptEquiv_symm hbc_eq) hbet)
      exact ((segCong_iff_ge a b a x).1 (segCong_of_ptEquiv (ptEquiv_refl a) hbx_eq)).1 hgt
    · have hab_eq : ptEquiv a b :=
        (ptEquiv_iff_segCong_null (c := a)).2
          (segCong_trans hiso ((ptEquiv_iff_segCong_null (c := a)).1 hac))
      have hbc_eq : ptEquiv b c := ptEquiv_trans (ptEquiv_symm hab_eq) hac
      have hbx_eq : ptEquiv b x :=
        bet_same_outer (bet_congr (ptEquiv_refl b) (ptEquiv_refl x) (ptEquiv_symm hbc_eq) hbet)
      exact ((segCong_iff_ge a b a x).1 (segCong_of_ptEquiv (ptEquiv_refl a) hbx_eq)).1 hgt
    · have hbx_eq : ptEquiv b x :=
        bet_same_outer (bet_congr (ptEquiv_refl b) (ptEquiv_refl x) (ptEquiv_symm hbc) hbet)
      exact ((segCong_iff_ge a b a x).1 (segCong_of_ptEquiv (ptEquiv_refl a) hbx_eq)).1 hgt
  · refine false_stable.dne_elim hncol fun hnc ↦ ?_
    have hgt_ac : segGt a x a c := segGt_of_cong_right hgt hiso
    have hbx : ptApart b x := ptApart_symm (axU3 a x b (segGt_symm_left hgt))
    have hxc : ptApart x c := axU3 a x c (segGt_symm_left hgt_ac)
    have hsbet : sbet b x c := ⟨hbet, hbx, hxc⟩
    have hnc_axc : ptSegApart a x c :=
      ptSegApart_of_col_col hnc hxc (col_swap₂₃ hbet.1) (col_self₂₃ b c)
    have hnc_abx : ptSegApart a b x :=
      ptSegApart_of_col_col hnc hbx (col_self₁₃ b c) (col_swap₂₃ hbet.1)
    obtain ⟨u, habu, _⟩ := exists_sbet_cong_extend (ptSegApart_ptApart₁₂ hnc)
      (ptSegApart_ptApart₁₂ hnc)
    obtain ⟨v, hacv, _⟩ := exists_sbet_cong_extend (ptSegApart_ptApart₁₃ hnc)
      (ptSegApart_ptApart₁₃ hnc)
    have hiso_ang : angleCong a b c a c b := (euclid_prop5 a b c u v hiso hnc habu hacv).1
    have haxc_abx : angleLt a x c a b x :=
      angleLt_of_angleCong_left (angleCong_symm_rays (ptSegApart_ptApart₁₂ hnc_axc) hxc)
        (angleLt_of_angleCong_right (euclid_prop18 a c x (ptSegApart_swap₂₃ hnc_axc) hgt_ac)
          (angleCong_trans (angleCong_of_out (out_refl (ptApart_symm (ptSegApart_ptApart₁₃ hnc)))
            (out_of_sbet (sbet_symm hsbet)))
            (angleCong_trans (angleCong_symm hiso_ang)
              (angleCong_of_out (out_refl (ptApart_symm (ptSegApart_ptApart₁₂ hnc)))
                (out_symm (out_of_sbet hsbet)))))
          (ptSegApart_swap₂₃ hnc_axc))
    have habx_axc : angleLt a b x a x c :=
      angleLt_of_angleCong_right
        (exterior_angle_lt (sbet_symm hsbet) (ptSegApart_swap₂₃ hnc_abx))
        (angleCong_symm_rays (ptApart_symm hxc) (ptApart_symm (ptSegApart_ptApart₁₂ hnc_axc)))
        (ptSegApart_swap₁₃ hnc_axc)
    exact angleLt_irrefl (angleLt_trans haxc_abx habx_axc hnc_axc hnc_abx hnc_axc)

/-- Helper: ordering of three collinear points determined by `left p`. -/
private theorem bet_of_left_order {p u v w : Point}
    (h1 : left p u v) (h2 : left p v w) (hcol : col u v w) : bet u v w := by
  have huv : ptApart u v := left_ptApart₂₃ h1
  have hvw : ptApart v w := left_ptApart₂₃ h2
  refine (bet_stable u v w).dne_elim (collinear_cases u v w hcol) fun hc ↦ ?_
  rcases hc with h | h | h | h_uv | h_uw | h_vw
  · exact h
  · exact False.elim (left_not_swap h2 (left_of_bet_outer_right h1 h))
  · exact False.elim (left_not_swap h1 (left_of_bet_outer_left h2 h))
  · exact False.elim (h_uv huv)
  · exact False.elim (left_not_swap h1 (left_congr (ptEquiv_refl p) (ptEquiv_refl v)
      (ptEquiv_symm h_uw) h2))
  · exact False.elim (h_vw hvw)

/-- Constructive midpoint distance bound: if `a` is the midpoint of `b'a'` (`ab' ≅ aa'`) and
`SB(b', q, a')`, then `ab' > aq`. -/
theorem segGt_of_midpoint_sbet {b' a a' q : Point}
    (hmid : bet b' a a') (heq : segCong a b' a a') (hq : sbet b' q a') :
    segGt a b' a q := by
  have hab' : ptApart a b' := by
    rcases axC1 b' a' a (sbet_ptApart_outer hq) with h | h
    · exact ptApart_symm h
    · exact ptApart_of_segCong (ptApart_symm h) (segCong_symm heq)
  have haa' : ptApart a a' := ptApart_of_segCong hab' heq
  obtain ⟨c₁, hc₁_sbet, hb'c₁_c₁a⟩ := euclid_prop10 b' a (ptApart_symm hab')
  obtain ⟨c₂, hc₂_sbet, hac₂_c₂a'⟩ := euclid_prop10 a a' haa'
  have hc₁a_ac₂ : segCong a c₁ a c₂ := by
    rw [segCong_iff_ge]
    have hhalves : ∀ u m v u' m' v' : Point,
        bet u m v → segCong u m m v → bet u' m' v' → segCong u' m' m' v' →
        segCong u v u' v' → segGe u m u' m' := by
      intro u m v u' m' v' h1 hm1 h2 hm2 huv hgt
      have hm_gt : segGt m' v' m v :=
        segGt_of_cong_right (segGt_of_cong_left hm2 hgt) hm1
      exact ((segCong_iff_ge u v u' v').1 huv).1 (seg_add_gt_right h2 h1 (axU2 _ _ _ _ hgt) hm_gt)
    have hac₁_rev : segCong a c₁ c₁ b' :=
      segCong_symm (segCong_swap_left (segCong_swap_right hb'c₁_c₁a))
    exact ⟨hhalves a c₁ b' a c₂ a' (bet_symm hc₁_sbet.1) hac₁_rev hc₂_sbet.1 hac₂_c₂a' heq,
           hhalves a c₂ a' a c₁ b' hc₂_sbet.1 hac₂_c₂a' (bet_symm hc₁_sbet.1) hac₁_rev
             (segCong_symm heq)⟩
  obtain ⟨p, hp⟩ := exists_left (sbet_ptApart_outer hq)
  have hcol_q : col b' a' q := col_swap₂₃ hq.1.1
  have hcol_a : col b' a' a := col_swap₂₃ hmid.1
  have hcol_c₁ : col b' a' c₁ := col_swap₂₃ (bet_trans_left hc₁_sbet.1 hmid).1
  have hcol_c₂ : col b' a' c₂ := col_swap₂₃ (bet_trans_right hmid hc₂_sbet.1).1
  have hpb'a : left p b' a := left_of_bet_inner_left hp hmid (ptApart_symm hab')
  have hpaa' : left p a a' := left_of_bet_inner_right hp hmid haa'
  have hpc₁a : left p c₁ a := left_of_bet_inner_right hpb'a hc₁_sbet.1 hc₁_sbet.2.2
  have hpac₂ : left p a c₂ := left_of_bet_inner_left hpaa' hc₂_sbet.1 hc₂_sbet.2.1
  have hpb'q : left p b' q := left_of_bet_inner_left hp hq.1 hq.2.1
  have hpqa' : left p q a' := left_of_bet_inner_right hp hq.1 hq.2.2
  have hleft_case : left p q a → segGt a b' a q := fun hpqa ↦ by
    have hbet_b'qa : bet b' q a :=
      bet_of_left_order hpb'q hpqa
        (col_trans₃ (sbet_ptApart_outer hq) (col_self₁₃ b' a') hcol_q hcol_a)
    exact axU6 a q b' (bet_symm hbet_b'qa) (ptApart_symm hq.2.1)
  have hright_case : left p a q → segGt a b' a q := fun hpaq ↦ by
    have hbet_aqa' : bet a q a' :=
      bet_of_left_order hpaq hpqa'
        (col_trans₃ (sbet_ptApart_outer hq) hcol_a hcol_q (col_self₂₃ b' a'))
    exact segGt_of_cong_left (segCong_symm heq) (axU6 a q a' hbet_aqa' hq.2.2)
  rcases axC1 c₁ a q hc₁_sbet.2.2 with hqc₁ | hqa
  · rcases ptSegApart_of_col_col (Or.inl hp) (ptApart_symm hqc₁) hcol_q hcol_c₁ with
      hqc₁_l | hc₁q_l
    · have hbet_qc₁a : bet q c₁ a :=
        bet_of_left_order hqc₁_l hpc₁a (col_trans₃ (sbet_ptApart_outer hq) hcol_q hcol_c₁ hcol_a)
      exact hleft_case (left_of_bet_outer_left hqc₁_l hbet_qc₁a)
    · rcases axC1 a c₂ q hc₂_sbet.2.1 with hqa | hqc₂
      · rcases ptSegApart_of_col_col (Or.inl hp) hqa hcol_a hcol_q with hpaq | hpqa
        · exact hright_case hpaq
        · exact hleft_case hpqa
      · rcases ptSegApart_of_col_col (Or.inl hp) (ptApart_symm hqc₂) hcol_q hcol_c₂ with
          hqc₂_l | hc₂q_l
        · have hbet_c₁ac₂ : bet c₁ a c₂ :=
            bet_inner_trans_right hc₁_sbet.1 (axU9 b' a c₂ a' hmid hc₂_sbet.1)
          have hbet_c₁qc₂ : bet c₁ q c₂ :=
            bet_of_left_order hc₁q_l hqc₂_l
              (col_trans₃ (sbet_ptApart_outer hq) hcol_c₁ hcol_q hcol_c₂)
          have hge_ac₁_aq : segGe a c₁ a q := by
            have hcol_aqc₁ : col a q c₁ :=
              col_trans₃ (sbet_ptApart_outer hq) hcol_a hcol_q hcol_c₁
            refine (segGe_stable a c₁ a q).dne_elim (collinear_cases a q c₁ hcol_aqc₁) fun hc ↦ ?_
            rcases hc with h | h | h | haq | hac₁ | hqc₁'
            · exact h.2.1
            · exact segGe_of_cong_left (segCong_symm hc₁a_ac₂)
                (bet_inner_trans_right h hbet_c₁qc₂).2.1
            · exact False.elim (bet_antisymm hbet_c₁qc₂
                (bet_outer_trans_left h hbet_c₁ac₂ hc₁_sbet.2.2) hqc₁)
            · exact segGe_of_cong_right (axU1 a a c₁)
                (segCong_symm ((ptEquiv_iff_segCong_null (c := a)).1 haq))
            · exact False.elim (hac₁ (ptApart_symm hc₁_sbet.2.2))
            · exact segGe_of_cong_right (segGe_refl a c₁)
                (segCong_of_ptEquiv (ptEquiv_refl a) (ptEquiv_symm hqc₁'))
          exact axU4 a b' a c₁ a q
            (axU6 a c₁ b' (bet_symm hc₁_sbet.1) (ptApart_symm hc₁_sbet.2.1)) hge_ac₁_aq
        · have hbet_ac₂q : bet a c₂ q :=
            bet_of_left_order hpac₂ hc₂q_l
              (col_trans₃ (sbet_ptApart_outer hq) hcol_a hcol_c₂ hcol_q)
          exact hright_case (left_of_bet_outer_left hpac₂ hbet_ac₂q)
  · rcases ptSegApart_of_col_col (Or.inl hp) hqa hcol_a hcol_q with hpaq | hpqa
    · exact hright_case hpaq
    · exact hleft_case hpqa

/-- Core constructive angle-copying data: copies `∠def` onto `ab` on either the left (`side = true`)
or right (`side = false`) half-plane. -/
private theorem exists_angleCong_side {a b d e f : Point}
    (hab : ptApart a b) (hnc : ptSegApart d e f) (onLeft : Bool) :
    ∃ p : Point, (if onLeft then left p a b else left p b a) ∧ angleCong d e f b a p := by
  have hed : ptApart e d := ptApart_symm (ptSegApart_ptApart₁₂ hnc)
  have hef : ptApart e f := ptSegApart_ptApart₂₃ hnc
  obtain ⟨f₁, hf₁_out, hef₁⟩ := exists_out_cong hef hed
  have hnc₁ : ptSegApart d e f₁ := ptSegApart_of_out_both hnc (out_refl hed) hf₁_out
  have hdf₁ : ptApart d f₁ := ptSegApart_ptApart₁₃ hnc₁
  obtain ⟨m, hm_sbet, hdm_mf₁⟩ := euclid_prop10 d f₁ hdf₁
  have hem : ptApart e m := ptApart_vertex_of_bet hnc₁ hm_sbet.1
  have hed_ge_em : segGe e d e m := segGe_of_bet_isosceles hm_sbet.1 (segCong_symm hef₁)
  obtain ⟨m', hem'_out, hem'⟩ := exists_out_cong hem hed
  have hbet_emm' : bet e m m' := by
    obtain ⟨q, heqm, hqm⟩ := geo_extend_exists m e e m (ptApart_symm hem)
    have hqe : ptApart q e := ptApart_symm (ptApart_of_segCong hem (segCong_symm hqm))
    have hqem' : bet q e m' := by
      refine (bet_stable q e m').not_and_not_elim hem'_out.2.2 (fun h1 ↦ ?_) (fun h2 ↦ ?_)
      · exact bet_outer_trans_left (bet_symm heqm) h1 hem
      · exact axU9 q e m' m (bet_symm heqm) h2
    exact bet_of_same_ray_ge hqe (bet_symm heqm) hqem'
      (segGe_of_cong_left (segCong_symm hem') hed_ge_em)
  obtain ⟨b', hb'_out, hab'⟩ := exists_out_cong hab hed
  obtain ⟨a', hmid, haa'⟩ := geo_extend_exists b' a e d (ptApart_symm hb'_out.2.1)
  have h2r_gt : segGt b' a' d m' := by
    obtain ⟨d₂, hded₂, hed₂⟩ := geo_extend_exists d e e f₁ (ptApart_symm hed)
    have hdd₂_ge_df₁ : segGe d d₂ d f₁ := triangle_ineq_ge hded₂ hed₂
    have hdd₂_ba' : segCong d d₂ b' a' :=
      seg_add hded₂ hmid (segCong_swap_right (segCong_swap_left (segCong_symm hab')))
        (segCong_trans hed₂ (segCong_trans hef₁ (segCong_symm haa')))
    have hge_r_dm : segGe a b' d m := by
      intro hgt
      have hgt2 : segGt m f₁ a a' :=
        segGt_of_cong_right (segGt_of_cong_left hdm_mf₁ hgt)
          (segCong_trans hab' (segCong_symm haa'))
      exact segGe_of_cong_left hdd₂_ba' hdd₂_ge_df₁
        (seg_add_gt_right hm_sbet.1 hmid (axU2 _ _ _ _ (segGt_symm_right hgt)) hgt2)
    have hgt_r_mm' : segGt a a' m m' :=
      segGt_of_cong_left (segCong_symm (segCong_trans haa' (segCong_symm hem')))
        (segGt_symm_left (segGt_symm_right (axU6 m' m e (bet_symm hbet_emm') (ptApart_symm hem))))
    obtain ⟨w, hdmw, hmw⟩ := geo_extend_exists d m m m' hm_sbet.2.1
    exact axU4 b' a' d w d m'
      (seg_add_gt_right hmid hdmw (segGe_symm_left hge_r_dm)
        (segGt_of_cong_right hgt_r_mm' (segCong_symm hmw)))
      (triangle_ineq_ge hdmw hmw)
  have hdm'_ap : ptApart d m' := by
    have hnc_dme : ptSegApart d e m := ptSegApart_sub_left hnc₁ hm_sbet
    exact ptSegApart_ptApart₁₃ (ptSegApart_of_out_both hnc_dme (out_refl hed) hem'_out)
  obtain ⟨q, hq_sbet, hb'q⟩ := exists_sbet_cong hdm'_ap h2r_gt
  have hab'_gt_aq : segGt a b' a q := segGt_of_midpoint_sbet hmid
    (segCong_trans hab' (segCong_symm haa')) hq_sbet
  have hb'q_ap : ptApart b' q := ptApart_of_segCong hdm'_ap (segCong_symm hb'q)
  -- Apply C5 on the chosen side to obtain the half-angle vertex `p₁`.
  obtain ⟨p₁, hap₁, hb'p₁, hp₁_side⟩ :
      ∃ p₁ : Point, segCong a b' a p₁ ∧ segCong b' p₁ d m' ∧
        (if onLeft then left p₁ a b' else left p₁ b' a) := by
    cases onLeft
    · obtain ⟨p₁, hb'p₁, hap₁, hside⟩ := axC5 b' q a b' (ptApart_symm hb'_out.2.1)
        ⟨q, b', segCong_refl b' q, hab'_gt_aq, segCong_refl a b',
         segGt_null_of_ptApart hb'q_ap⟩
      exact ⟨p₁, hap₁, segCong_trans (segCong_symm hb'p₁) hb'q, hside⟩
    · obtain ⟨p₁, hap₁, hb'p₁, hside⟩ := axC5 a b' b' q hb'_out.2.1
        ⟨b', q, segCong_refl a b', segGt_null_of_ptApart hb'q_ap,
         segCong_refl b' q, hab'_gt_aq⟩
      exact ⟨p₁, hap₁, segCong_trans (segCong_symm hb'p₁) hb'q, hside⟩
  have hap₁_ap : ptApart a p₁ := ptApart_of_segCong hb'_out.2.1 hap₁
  have hap₁_ge_em : segGe a p₁ e m :=
    segGe_of_cong_left (segCong_trans (segCong_symm hab') hap₁) hed_ge_em
  obtain ⟨m₁, ham₁p₁, ham₁_em⟩ := exists_bet_cong hap₁_ap hap₁_ge_em
  have hm₁p₁ : segCong m₁ p₁ m m' :=
    seg_sub ham₁p₁ hbet_emm' ham₁_em
      (segCong_trans (segCong_symm hap₁) (segCong_trans hab' (segCong_symm hem')))
  have hb'm₁_dm : segCong b' m₁ d m :=
    segCong_swap_right (segCong_swap_left
      (inner_five_segment ham₁p₁ hbet_emm' ham₁_em hm₁p₁ hab'
        (segCong_swap_right (segCong_swap_left hb'p₁))))
  have hb'm₁_ap : ptApart b' m₁ := ptApart_of_segCong hm_sbet.2.1 (segCong_symm hb'm₁_dm)
  obtain ⟨p, hb'm₁p, hm₁p_mf₁⟩ := geo_extend_exists b' m₁ m f₁ hb'm₁_ap
  have hap_ef₁ : segCong a p e f₁ :=
    segCong_swap_right (segCong_swap_left
      (axU10 b' m₁ p a d m f₁ e hb'm₁_ap hb'm₁p hm_sbet.1 hb'm₁_dm hm₁p_mf₁
        (segCong_swap_right (segCong_swap_left hab'))
        (segCong_swap_right (segCong_swap_left ham₁_em))))
  have hb'p_df₁ : segCong b' p d f₁ := seg_add hb'm₁p hm_sbet.1 hb'm₁_dm hm₁p_mf₁
  have hap_ap : ptApart a p := ptApart_of_segCong hf₁_out.2.1 (segCong_symm hap_ef₁)
  have ham₁_ap : ptApart a m₁ := ptApart_of_segCong hem (segCong_symm ham₁_em)
  have hang_fin : angleCong d e f b a p :=
    angleCong_trans (angleCong_of_out (out_refl hed) hf₁_out)
      (angleCong_trans (angleCong_of_cong (ptApart_symm hed) hf₁_out.2.1
        (ptApart_symm hb'_out.2.1) hap_ap (segCong_symm hab') (segCong_symm hap_ef₁)
        (segCong_symm hb'p_df₁))
        (angleCong_of_out (out_symm hb'_out) (out_refl hap_ap)))
  cases onLeft
  · have hm₁_r : left m₁ b' a :=
      left_convex b' a p₁ m₁ hp₁_side (Or.inr (out_symm (out_of_bet ham₁p₁ ham₁_ap)))
    have hp_r : left p b' a :=
      left_convex b' a m₁ p hm₁_r (Or.inl (out_of_bet hb'm₁p hb'm₁_ap))
    exact ⟨p, left_out_right_end hp_r (out_symm hb'_out), hang_fin⟩
  · have hm₁_l : left m₁ a b' :=
      left_convex a b' p₁ m₁ hp₁_side (Or.inl (out_symm (out_of_bet ham₁p₁ ham₁_ap)))
    have hp_l : left p a b' :=
      left_convex a b' m₁ p hm₁_l (Or.inr (out_of_bet hb'm₁p hb'm₁_ap))
    exact ⟨p, geo_left_out a b' b p hp_l (out_symm hb'_out), hang_fin⟩

/-- Constructive angle copying onto ray `ab` on the left half-plane (`left p a b`). -/
theorem exists_angleCong_left {a b d e f : Point}
    (hab : ptApart a b) (hnc : ptSegApart d e f) :
    ∃ p : Point, left p a b ∧ angleCong d e f b a p :=
  exists_angleCong_side hab hnc true

/-- Constructive angle copying onto ray `ab` on the right half-plane (`left p b a`). -/
theorem exists_angleCong_right {a b d e f : Point}
    (hab : ptApart a b) (hnc : ptSegApart d e f) :
    ∃ p : Point, left p b a ∧ angleCong d e f b a p :=
  exists_angleCong_side hab hnc false

/-! ### Perpendicular Separation, Euclid I.25 (`thm:E25`),
  and Angle-Sum Inequality (`lem:anglesumineq`) -/

/-- A point `a` apart from the midpoint `m` of `cp` with `ac ≅ ap` lies apart from line `cp`. -/
theorem perp_ptSegApart {a c m p : Point}
    (hmid : sbet c m p) (hcm : segCong c m m p) (hac : segCong a c a p) (ham : ptApart a m) :
    ptSegApart a c p := by
  have hcp : ptApart c p := sbet_ptApart_outer hmid
  obtain ⟨q, hcq, hpq, hq_left⟩ := exists_equilateral hcp
  have hqc_qp : segCong q c q p :=
    segCong_swap_right (segCong_swap_left (segCong_trans (segCong_symm hcq) hpq))
  have hcol_amq : col a m q := axU11 a m q c p hac (segCong_swap_left hcm) hqc_qp hcp
  have hq_cm : ptSegApart q c m :=
    ptSegApart_of_col_col (Or.inl hq_left) hmid.2.1 (col_self₁₃ c p) (col_swap₂₃ hmid.1.1)
  have ha_cm : ptSegApart a m c :=
    axU13 q m c a (ptSegApart_swap₂₃ hq_cm) ham (col_swap₂₃ hcol_amq)
  exact ptSegApart_of_col_col (ptSegApart_swap₂₃ ha_cm) hcp (col_self₁₃ c m) hmid.1.1

/-- Helper for Euclid I.25 under orientation `left c a b`. -/
private theorem euclid_prop25_left {a b c d e f : Point}
    (hc_left : left c a b) (hnc_d : ptSegApart d e f)
    (hab : segCong a b d e) (hac : segCong a c d f) (hgt : segGt b c e f) :
    angleLt e d f b a c := by
  have hab_ap : ptApart a b := left_ptApart₂₃ hc_left
  have hac_ap : ptApart a c := ptApart_symm (left_ptApart₁₂ hc_left)
  obtain ⟨p₀, hp₀_left, hang₀⟩ := exists_angleCong_left hab_ap (ptSegApart_swap₁₂ hnc_d)
  obtain ⟨p, hp_out, hap_ac⟩ := exists_out_cong (ptApart_symm (left_ptApart₁₂ hp₀_left)) hac_ap
  have hp_left : left p a b := left_convex a b p₀ p hp₀_left (Or.inl hp_out)
  have hang_p : angleCong e d f b a p :=
    angleCong_trans hang₀ (angleCong_of_out (out_refl hab_ap) hp_out)
  have hbp_ef : segCong b p e f :=
    segCong_symm (angleCong_congr_seg hang_p (segCong_symm hab)
      (segCong_trans (segCong_symm hac) (segCong_symm hap_ac)))
  have hbc_gt_bp : segGt b c b p := segGt_of_cong_right hgt (segCong_symm hbp_ef)
  have hcp_ap : ptApart c p := axU3 b c p (segGt_symm_left hbc_gt_bp)
  obtain ⟨m, hm_sbet, hcm_mp⟩ := euclid_prop10 c p hcp_ap
  have hm_left : left m a b := axU12 a b c p m hc_left hp_left hm_sbet.1
  have ham_ap : ptApart a m := ptApart_symm (left_ptApart₁₂ hm_left)
  have ha_cp : ptSegApart a c p := perp_ptSegApart hm_sbet hcm_mp (segCong_symm hap_ac) ham_ap
  have ha_pc : left a p c := by
    rcases ha_cp with hacp | hapc
    · exfalso
      have hcma : left c m a :=
        axU7 a c m (geo_left_out c p m a hacp (out_symm (out_of_sbet hm_sbet)))
      have hpam : left p a m :=
        strict_between_left_right m a m c p hcma (col_self₁₃ m a) hm_sbet
      have hbma : left b m a := left_cycle₂ hm_left
      obtain ⟨r, hr_ma, hr_bp⟩ := exists_col_sbet_of_opposite_sides hbma hpam
      have hrc_rp : segCong r c r p :=
        eq_dist_on_perp_bisector (ptApart_symm ham_ap) (segCong_swap_left hcm_mp)
          (segCong_symm hap_ac) hr_ma
      exact triangle_ineq_ge hr_bp.1 (segCong_symm hrc_rp) hbc_gt_bp
    · exact hapc
  have hb_pa : left b p a := left_cycle₂ hp_left
  have hc_ap : left c a p := left_cycle₂ ha_pc
  obtain ⟨p', hp'_pa, hp'_bc⟩ := exists_col_sbet_of_opposite_sides hb_pa hc_ap
  have hp'_left : left p' a b :=
    left_convex a b c p' hc_left (Or.inr (out_symm (out_of_sbet hp'_bc)))
  have hout_pp' : out a p p' :=
    out_of_left_col hp_left hp'_left (col_self₁₃ a b) (col_swap₁₂ hp'_pa)
  have hang_fin : angleCong e d f b a p' :=
    angleCong_trans hang_p (angleCong_of_out (out_refl hab_ap) hout_pp')
  have hnout : ¬out a b c := fun hout ↦ out_col hout (Or.inl (axU7 c a b hc_left))
  refine ⟨hnout, p', p', b, c, hang_fin, bet_self_right a p', out_refl hab_ap, out_refl hac_ap,
    ?_, hp'_bc.1, hp'_bc.2.2⟩
  intro hbet_bap'
  exact col_swap₁₃ hbet_bap'.1 (Or.inl hp'_left)

/-- Theorem `Euclid-Prop25` (`main.tex`, `thm:E25`):
hinge theorem converse. -/
theorem euclid_prop25 (a b c d e f : Point)
    (hnc_a : ptSegApart a b c) (hnc_d : ptSegApart d e f)
    (hab : segCong a b d e) (hac : segCong a c d f) (hgt : segGt b c e f) :
    angleLt e d f b a c := by
  rcases hnc_a with hl | hr
  · exact euclid_prop25_left (left_cycle₂ hl) hnc_d hab hac hgt
  · have hba_left : left b a c := left_cycle₂ hr
    have hnc_a' : ptSegApart a b c := Or.inr hr
    have hlt_swapped : angleLt f d e c a b :=
      euclid_prop25_left hba_left (ptSegApart_swap₂₃ hnc_d) hac hab
        (segGt_symm_left (segGt_symm_right hgt))
    exact angleLt_of_angleCong_left (angleCong_symm_rays (ptApart_symm (ptSegApart_ptApart₁₂ hnc_d))
      (ptSegApart_ptApart₁₃ hnc_d))
      (angleLt_of_angleCong_right hlt_swapped
        (angleCong_symm_rays (ptApart_symm (ptSegApart_ptApart₁₃ hnc_a'))
          (ptSegApart_ptApart₁₂ hnc_a'))
        (ptSegApart_swap₁₂ (ptSegApart_swap₂₃ hnc_a')))

/-- Lemma `hp-angle-sum-lt4` (`main.tex`, `lem:anglesumineq`):
monotonicity of angle summation under strict angle inequality. -/
theorem hp_angle_sum_lt4 (a b c x y z i j k a' b' c' x' y' z' i' j' k' : Point)
    (hsum1 : angleSum a b c x y z i j k)
    (hsum2 : angleSum a' b' c' x' y' z' i' j' k')
    (hijk : angleCong i j k i' j' k')
    (hnc_a' : ptSegApart a' b' c') (hnc_x' : ptSegApart x' y' z')
    (hnc_x : ptSegApart x y z) (hnc_i : ptSegApart i j k)
    (hlt : angleLt x' y' z' x y z) :
    angleLt a b c a' b' c' := by
  obtain ⟨p, p', d₁, f₁, habc_p, hxyz_p, hjpp', hd₁, hf₁, hsbet_p'⟩ := hsum1
  obtain ⟨q, q', d₂, f₂, ha'b'c'_q, hx'y'z'_q, hjqq', hd₂, hf₂, hsbet_q'⟩ := hsum2
  have hnc_d₁ : ptSegApart d₁ j f₁ := ptSegApart_of_out_both hnc_i hd₁ hf₁
  have hjp' : ptApart j p' := ptApart_vertex_of_bet hnc_d₁ hsbet_p'.1
  have hout_pp' : out j p p' := out_symm (out_of_bet hjpp' hjp')
  have habc_p' : angleCong a b c d₁ j p' :=
    angleCong_trans habc_p (angleCong_of_out hd₁ hout_pp')
  have hxyz_p' : angleCong f₁ j p' x y z :=
    angleCong_trans (angleCong_symm (angleCong_of_out hf₁ hout_pp')) hxyz_p
  have hd₂f₂_ap : ptApart d₂ f₂ := sbet_ptApart_outer hsbet_q'
  have hcong_21 : angleCong d₂ j' f₂ d₁ j f₁ :=
    angleCong_trans (angleCong_symm (angleCong_of_out hd₂ hf₂))
      (angleCong_trans (angleCong_symm hijk) (angleCong_of_out hd₁ hf₁))
  obtain ⟨d₃, f₃, r₃, hd₃, hf₃, hr₃_bet, hjd₃, hjf₃, hd₃r₃, hr₃f₃, hjr₃⟩ :=
    transport_interior_point hcong_21 hd₂f₂_ap hsbet_q'.1
  have hd₃r₃_ap : ptApart d₃ r₃ := ptApart_of_segCong hsbet_q'.2.1 (segCong_symm hd₃r₃)
  have hr₃f₃_ap : ptApart r₃ f₃ := ptApart_of_segCong hsbet_q'.2.2 (segCong_symm hr₃f₃)
  have hsbet_r₃ : sbet d₃ r₃ f₃ := ⟨hr₃_bet, hd₃r₃_ap, hr₃f₃_ap⟩
  have hnc_d₃ : ptSegApart d₃ j f₃ := ptSegApart_of_out_both hnc_d₁ hd₃ hf₃
  have hjr₃_ap : ptApart j r₃ := ptApart_vertex_of_bet hnc_d₃ hr₃_bet
  have hj'q'_ap : ptApart j' q' := ptApart_of_segCong hjr₃_ap hjr₃
  have hout_qq' : out j' q q' := out_symm (out_of_bet hjqq' hj'q'_ap)
  have ha'b'c'_r₃ : angleCong a' b' c' d₁ j r₃ :=
    angleCong_trans ha'b'c'_q
      (angleCong_trans (angleCong_of_out hd₂ hout_qq')
        (angleCong_trans (angleCong_of_cong (ptApart_symm hd₂.2.1) hj'q'_ap
          (ptApart_symm hd₃.2.1) hjr₃_ap (segCong_symm hjd₃) (segCong_symm hjr₃)
          (segCong_symm hd₃r₃))
          (angleCong_of_out (out_symm hd₃) (out_refl hjr₃_ap))))
  have hx'y'z'_r₃ : angleCong x' y' z' f₁ j r₃ :=
    angleCong_trans (angleCong_symm hx'y'z'_q)
      (angleCong_trans (angleCong_of_out hf₂ hout_qq')
        (angleCong_trans (angleCong_of_cong (ptApart_symm hf₂.2.1) hj'q'_ap
          (ptApart_symm hf₃.2.1) hjr₃_ap (segCong_symm hjf₃) (segCong_symm hjr₃)
          (segCong_swap_left (segCong_swap_right (segCong_symm hr₃f₃))))
          (angleCong_of_out (out_symm hf₃) (out_refl hjr₃_ap))))
  have hd₁_f₁_opp := opposite_sides_of_sbet_rays hnc_d₁ hd₃ hf₃ hsbet_r₃
  obtain ⟨r, hr_col, hr_sbet⟩ : ∃ r : Point, col j r₃ r ∧ sbet d₁ r f₁ := by
    rcases hd₁_f₁_opp with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact exists_col_sbet_of_opposite_sides hl hr
    · obtain ⟨r, hc, hs⟩ := exists_col_sbet_of_opposite_sides hl hr
      exact ⟨r, hc, sbet_symm hs⟩
  have hout_r₃r : out j r₃ r :=
    out_symm (out_of_interior_col hnc_d₁ hd₃ hf₃ hr_sbet hsbet_r₃ (col_swap₂₃ hr_col))
  have ha'b'c'_r : angleCong a' b' c' d₁ j r :=
    angleCong_trans ha'b'c'_r₃ (angleCong_of_out (out_refl hd₁.2.1) hout_r₃r)
  have hx'y'z'_r : angleCong x' y' z' f₁ j r :=
    angleCong_trans hx'y'z'_r₃ (angleCong_of_out (out_refl hf₁.2.1) hout_r₃r)
  have hlt_f₁ : angleLt f₁ j r f₁ j p' :=
    angleLt_of_angleCong_right
      (angleLt_of_angleCong_left (angleCong_symm hx'y'z'_r) hlt)
      (angleCong_symm hxyz_p') hnc_x
  obtain ⟨_, s, s', f₄, p₄, h_r_s, hjss', hf₄, hp₄, _, hbet_s', hs'p₄⟩ := hlt_f₁
  have hnc_f₁jp' : ptSegApart f₁ j p' := ptSegApart_sub_right hnc_d₁ hsbet_p'
  have hnc_f₄ : ptSegApart f₄ j p₄ := ptSegApart_of_out_both hnc_f₁jp' hf₄ hp₄
  have hjs' : ptApart j s' := ptApart_vertex_of_bet hnc_f₄ hbet_s'
  have hout_ss' : out j s' s := out_of_bet hjss' hjs'
  have hang_x'_s' : angleCong x' y' z' f₄ j s' :=
    angleCong_trans hx'y'z'_r (angleCong_trans h_r_s (angleCong_of_out hf₄ (out_symm hout_ss')))
  have hf₄s'_ap : ptApart f₄ s' := ptApart_outer_of_angleCong_ptSegApart hnc_x' hang_x'_s'
  have hsbet_s' : sbet f₄ s' p₄ := ⟨hbet_s', hf₄s'_ap, hs'p₄⟩
  have hout_rs' : out j r s' := by
    have hang_rf₁ : angleCong r j f₁ s' j f₁ :=
      angleCong_comm_left (angleCong_comm_right
        (angleCong_trans h_r_s (angleCong_of_out (out_refl hf₁.2.1) (out_symm hout_ss'))))
    rcases hnc_d₁ with hl | hr
    · have hr_jf₁ : left r j f₁ :=
        left_convex j f₁ d₁ r hl (Or.inr (out_symm (out_of_sbet (sbet_symm hr_sbet))))
      have hp'_jf₁ : left p' j f₁ :=
        left_convex j f₁ d₁ p' hl (Or.inr (out_symm (out_of_sbet (sbet_symm hsbet_p'))))
      have hp₄_jf₄ : left p₄ j f₄ :=
        left_convex j f₄ p' p₄ (geo_left_out j f₁ f₄ p' hp'_jf₁ hf₄) (Or.inl hp₄)
      have hs'_jf₁ : left s' j f₁ :=
        geo_left_out j f₄ f₁ s'
          (left_convex j f₄ p₄ s' hp₄_jf₄ (Or.inr (out_symm (out_of_sbet hsbet_s'))))
          (out_symm hf₄)
      exact same_side_out_of_angleCong hr_jf₁ hs'_jf₁ hang_rf₁
    · have hr_f₁j : left r f₁ j :=
        left_convex f₁ j d₁ r hr (Or.inl (out_symm (out_of_sbet (sbet_symm hr_sbet))))
      have hp'_f₁j : left p' f₁ j :=
        left_convex f₁ j d₁ p' hr (Or.inl (out_symm (out_of_sbet (sbet_symm hsbet_p'))))
      have hp₄_f₄j : left p₄ f₄ j :=
        left_convex f₄ j p' p₄ (left_out_right_end hp'_f₁j hf₄) (Or.inr hp₄)
      have hs'_f₁j : left s' f₁ j :=
        left_out_right_end
          (left_convex f₄ j p₄ s' hp₄_f₄j (Or.inl (out_symm (out_of_sbet hsbet_s'))))
          (out_symm hf₄)
      exact same_side_out_of_angleCong_right hr_f₁j hs'_f₁j hang_rf₁
  have hf₁_p'_opp := opposite_sides_of_sbet_rays hnc_f₁jp' hf₄ hp₄ hsbet_s'
  obtain ⟨r', hr'_js', hr'_f₁p'⟩ : ∃ r' : Point, col j s' r' ∧ sbet f₁ r' p' := by
    rcases hf₁_p'_opp with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact exists_col_sbet_of_opposite_sides hl hr
    · obtain ⟨r', hc, hs⟩ := exists_col_sbet_of_opposite_sides hl hr
      exact ⟨r', hc, sbet_symm hs⟩
  have hr'_jr : col j r r' :=
    col_trans₃ hjs' (col_self₁₃ j s') (col_swap₂₃ (out_col hout_rs')) hr'_js'
  have hnc_d₁jr : ptSegApart d₁ j r := ptSegApart_sub_left hnc_d₁ hr_sbet
  have hr_eq_r' : ptEquiv r r' :=
    geo_intersection_unicity j r d₁ f₁ r r'
      (fun hc ↦ hc (ptSegApart_cycle hnc_d₁jr))
      (sbet_ptApart_outer hsbet_p') (col_self₂₃ j r) hr'_jr
      (col_swap₂₃ hr_sbet.1.1)
      (col_swap₂₃ (bet_trans_right hsbet_p'.1 (bet_symm hr'_f₁p'.1)).1)
  have hsbet_f₁rp' : sbet f₁ r p' :=
    sbet_congr (ptEquiv_refl f₁) (ptEquiv_symm hr_eq_r') (ptEquiv_refl p') hr'_f₁p'
  have hsbet_d₁p'r : sbet d₁ p' r :=
    ⟨axU9 d₁ p' r f₁ hsbet_p'.1 (sbet_symm hsbet_f₁rp').1,
     hsbet_p'.2.1, (sbet_symm hsbet_f₁rp').2.1⟩
  have hlt_raw : angleLt a b c a' b' c' :=
    angleLt_of_angleCong_right
      (angleLt_of_angleCong_left habc_p' (angleLt_of_sbet hnc_d₁jr hsbet_d₁p'r))
      (angleCong_symm ha'b'c'_r) hnc_d₁jr
  exact ⟨fun hout ↦ out_col hout (ptSegApart_swap₁₂ hnc_a'), hlt_raw.2⟩

end Papers.arxiv_2112_11182

end
