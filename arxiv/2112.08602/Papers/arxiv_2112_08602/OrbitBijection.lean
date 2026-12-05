module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Salkinder, "$n \times n \times n$
   Rubik's Cubes and God's Number", arXiv:2112.08602, https://arxiv.org/abs/2112.08602. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08602.OrbitPartition

/-!
# Mutual Invertibility of Cubie-Orbit Partition and Permutation Group Conjugation

This module proves that `RubiksCube.orbitToSticker` and `RubiksCube.stickerToOrbit` from
`Papers.arxiv_2112_08602.OrbitPartition` are mutual inverses for every cube size $n \ge 2$,
yielding the equivalence `RubiksCube.orbitEquiv` (`OrbitSticker n ≃ Sticker n`) and the group
isomorphism `RubiksCube.orbitPermEquiv` (`Equiv.Perm (OrbitSticker n) ≃* Equiv.Perm (Sticker n)`).

## Main declarations

- `RubiksCube.orbitToSticker_stickerToOrbit`, `RubiksCube.stickerToOrbit_orbitToSticker`:
  mutual inverse identities for `orbitToSticker` and `stickerToOrbit`.
- `RubiksCube.orbitEquiv`: bijective partition `OrbitSticker n ≃ Sticker n` (`2 ≤ n`).
- `RubiksCube.orbitPermEquiv`: group isomorphism
  `Equiv.Perm (OrbitSticker n) ≃* Equiv.Perm (Sticker n)`.

## Source correspondence

Corresponds to Section 2 and Section 3.1 of `arXiv:2112.08602` (v1, 2021-12-15).

## Formalization Notes

None in this bijection layer.
-/

public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Left Inverse: `orbitToSticker (stickerToOrbit s) = s` -/

private lemma eq_mul_signOfBool_of_abs_eq {x R : ℤ} (hR : 0 < R) (hx : |x| = R) :
    R * signOfBool (boolOfSign x) = x := by
  have h1 : boolOfSign x = decide (0 < x) := rfl
  rcases le_or_gt 0 x with h | h
  · have hpos : 0 < x := lt_of_lt_of_le hR (abs_of_nonneg h ▸ hx.symm.le)
    have hb : boolOfSign x = true := by rw [h1, decide_eq_true_iff]; exact hpos
    rw [hb, signOfBool_true, mul_one, abs_of_pos hpos] at *
    exact hx.symm
  · have hb : boolOfSign x = false := by rw [h1, decide_eq_false_iff_not]; omega
    rw [hb, signOfBool_false, mul_neg_one, abs_of_neg h] at *
    omega

private lemma boolOfSign_mul_pos {R y : ℤ} (hR : 0 < R) :
    boolOfSign (R * y) = boolOfSign y := by
  change decide (0 < R * y) = decide (0 < y)
  simp [mul_pos_iff_of_pos_left hR]

private lemma corner_ofFrame_id (f : Face) (bu bv : Bool) :
    let c := CornerPos.ofVec (Face.ofFrame f (signOfBool bu) (signOfBool bv) 1)
    (∀ a : Axis, c.vec a = Face.ofFrame f (signOfBool bu) (signOfBool bv) 1 a) ∧
      cornerStickerFace (c, c.orientOfAxis f.axis) = f := by
  cases f
  all_goals cases bu
  all_goals cases bv
  all_goals refine ⟨fun a ↦ by
    cases a
    all_goals rfl, rfl⟩

private lemma singleEdge_ofFrame_id1 (f : Face) (bu : Bool) :
    let e := SingleEdgePos.ofVec (Face.ofFrame f (signOfBool bu) 0 1)
    (∀ a : Axis, e.vec a = Face.ofFrame f (signOfBool bu) 0 1 a) ∧
      singleEdgeStickerFace (e, e.orientOfAxis f.axis) = f := by
  cases f
  all_goals cases bu
  all_goals refine ⟨fun a ↦ by
    cases a
    all_goals rfl, rfl⟩

private lemma singleEdge_ofFrame_id2 (f : Face) (bv : Bool) :
    let e := SingleEdgePos.ofVec (Face.ofFrame f 0 (signOfBool bv) 1)
    (∀ a : Axis, e.vec a = Face.ofFrame f 0 (signOfBool bv) 1 a) ∧
      singleEdgeStickerFace (e, e.orientOfAxis f.axis) = f := by
  cases f
  all_goals cases bv
  all_goals refine ⟨fun a ↦ by
    cases a
    all_goals rfl, rfl⟩

private lemma coupledEdge_ofFrame_id1 (f : Face) (bu bv : Bool) :
    let e := CoupledEdgePos.ofVecs (Face.ofFrame f (signOfBool bu) 0 1)
      (Face.ofFrame f 0 (signOfBool bv) 0)
    (∀ a : Axis, e.outerVec a = Face.ofFrame f (signOfBool bu) 0 1 a) ∧
      (∀ a : Axis, e.innerVec a = Face.ofFrame f 0 (signOfBool bv) 0 a) ∧
      coupledEdgeStickerFace (e, e.orientOfAxis f.axis) = f := by
  cases f
  all_goals cases bu
  all_goals cases bv
  all_goals refine ⟨fun a ↦ by
    cases a
    all_goals rfl, fun a ↦ by
    cases a
    all_goals rfl, rfl⟩

private lemma coupledEdge_ofFrame_id2 (f : Face) (bu bv : Bool) :
    let e := CoupledEdgePos.ofVecs (Face.ofFrame f 0 (signOfBool bv) 1)
      (Face.ofFrame f (signOfBool bu) 0 0)
    (∀ a : Axis, e.outerVec a = Face.ofFrame f 0 (signOfBool bv) 1 a) ∧
      (∀ a : Axis, e.innerVec a = Face.ofFrame f (signOfBool bu) 0 0 a) ∧
      coupledEdgeStickerFace (e, e.orientOfAxis f.axis) = f := by
  cases f
  all_goals cases bu
  all_goals cases bv
  all_goals refine ⟨fun a ↦ by
    cases a
    all_goals rfl, fun a ↦ by
    cases a
    all_goals rfl, rfl⟩

private lemma centerCorner_ofFrame_id (f : Face) (bu bv : Bool) :
    let q := centerCornerQuadOfSigns (signOfBool bu) (signOfBool bv)
    (∀ a : Axis, CenterCornerPos.outerVec (f, q) a = f.normalVec a) ∧
      (∀ a : Axis, CenterCornerPos.innerVec (f, q) a =
        Face.ofFrame f (signOfBool bu) (signOfBool bv) 0 a) := by
  cases f
  all_goals cases bu
  all_goals cases bv
  all_goals refine ⟨fun a ↦ by
    cases a
    all_goals rfl, fun a ↦ by
    cases a
    all_goals rfl⟩

private lemma centerCornerQuad_scale {d u v : ℤ} (hd : 0 < d) :
    centerCornerQuadOfSigns (d * signOfBool (boolOfSign u)) (d * signOfBool (boolOfSign v)) =
      centerCornerQuadOfSigns (signOfBool (boolOfSign u)) (signOfBool (boolOfSign v)) := by
  change (if 0 < d * signOfBool (boolOfSign u) then
      if 0 < d * signOfBool (boolOfSign v) then 0 else 1
    else if 0 < d * signOfBool (boolOfSign v) then 3 else 2) =
    if 0 < signOfBool (boolOfSign u) then
      if 0 < signOfBool (boolOfSign v) then 0 else 1
    else if 0 < signOfBool (boolOfSign v) then 3 else 2
  simp [mul_pos_iff_of_pos_left hd]

private lemma centerEdge_ofFrame_id (f : Face) (r : Fin 4) (a : Axis) :
    (CenterEdgePos.outerVec (f, r) a = f.normalVec a) ∧
    (match r with
    | 0 => CenterEdgePos.firstVec (f, r) a = f.tangentU a ∧
        CenterEdgePos.secondVec (f, r) a = f.tangentV a
    | 1 => CenterEdgePos.firstVec (f, r) a = -f.tangentV a ∧
        CenterEdgePos.secondVec (f, r) a = f.tangentU a
    | 2 => CenterEdgePos.firstVec (f, r) a = -f.tangentU a ∧
        CenterEdgePos.secondVec (f, r) a = -f.tangentV a
    | 3 => CenterEdgePos.firstVec (f, r) a = f.tangentV a ∧
        CenterEdgePos.secondVec (f, r) a = -f.tangentU a) := by
  cases f
  all_goals fin_cases r
  all_goals cases a
  all_goals exact ⟨rfl, rfl, rfl⟩

private lemma ofFrame_def (f : Face) (u v w : ℤ) (a : Axis) :
    Face.ofFrame f u v w a = u * f.tangentU a + v * f.tangentV a + w * f.normalVec a := rfl

private lemma ofFrame_linear (f : Face) (u₁ v₁ w₁ u₂ v₂ w₂ c₁ c₂ : ℤ) (a : Axis) :
    c₁ * Face.ofFrame f u₁ v₁ w₁ a + c₂ * Face.ofFrame f u₂ v₂ w₂ a =
      Face.ofFrame f (c₁ * u₁ + c₂ * u₂) (c₁ * v₁ + c₂ * v₂) (c₁ * w₁ + c₂ * w₂) a := by
  rw [ofFrame_def, ofFrame_def, ofFrame_def]; ring

private lemma sticker_pos_eq_ofFrame {n : ℕ} (s : Sticker n) :
    s.pos = Face.ofFrame s.norm
      (Face.dot s.pos s.norm.tangentU) (Face.dot s.pos s.norm.tangentV) ((n : ℤ) - 1) := by
  have hnorm : Face.dot s.pos s.norm.normalVec = (n : ℤ) - 1 := by
    rw [Face.dot_normalVec, s.on_face, ← mul_assoc, s.norm.sign_sq, one_mul]
  rw [← hnorm]
  exact (Face.ofFrame_dot s.norm s.pos).symm

private lemma corner_ofVec_scale {R : ℤ} (hR : 0 < R) (v : Axis → ℤ) :
    CornerPos.ofVec (fun a ↦ R * v a) = CornerPos.ofVec v := by
  change (boolOfSign (R * v .x), boolOfSign (R * v .y), boolOfSign (R * v .z)) =
    (boolOfSign (v .x), boolOfSign (v .y), boolOfSign (v .z))
  simp [boolOfSign_mul_pos hR]

theorem orbitToSticker_stickerToOrbit {n : ℕ} (hn : 2 ≤ n) (s : Sticker n) :
    orbitToSticker hn (stickerToOrbit hn s) = s := by
  let R : ℤ := (n : ℤ) - 1
  let f := s.norm
  let u := Face.dot s.pos f.tangentU
  let v := Face.dot s.pos f.tangentV
  have hR : 0 < R := by dsimp only [R]; omega
  have hspos : s.pos = Face.ofFrame f u v R := sticker_pos_eq_ofFrame s
  rcases sticker_uv_cases hn s with
    hcorner | hse1 | hse2 | hce1 | hce2 | hfc | hcc | ⟨hu_lt, hv_lt, huv_ne, hquad⟩
  · rw [stickerToOrbit_of_corner hn s hcorner]
    have hu_eq : R * signOfBool (boolOfSign u) = u := eq_mul_signOfBool_of_abs_eq hR hcorner.1
    have hv_eq : R * signOfBool (boolOfSign v) = v := eq_mul_signOfBool_of_abs_eq hR hcorner.2
    have hpos_sc : s.pos = fun a ↦
        R * Face.ofFrame f (signOfBool (boolOfSign u)) (signOfBool (boolOfSign v)) 1 a := by
      funext a
      calc s.pos a = Face.ofFrame f u v R a := congrFun hspos a
        _ = Face.ofFrame f (R * signOfBool (boolOfSign u)) (R * signOfBool (boolOfSign v))
              (R * 1) a := by rw [hu_eq, hv_eq, mul_one]
        _ = R * Face.ofFrame f (signOfBool (boolOfSign u)) (signOfBool (boolOfSign v)) 1 a := by
            have h := ofFrame_linear f (signOfBool (boolOfSign u)) (signOfBool (boolOfSign v))
              1 0 0 0 R 0 a
            simpa only [zero_mul, add_zero] using h.symm
    have hc_eq : CornerPos.ofVec s.pos = CornerPos.ofVec
        (Face.ofFrame f (signOfBool (boolOfSign u)) (signOfBool (boolOfSign v)) 1) := by
      rw [hpos_sc]; exact corner_ofVec_scale hR _
    have hid := corner_ofFrame_id f (boolOfSign u) (boolOfSign v)
    rw [← hc_eq] at hid
    refine Sticker.ext (funext fun a ↦ ?_) (by rw [orbitToSticker_corner_norm, hid.2])
    rw [orbitToSticker_corner_pos]
    calc ((n : ℤ) - 1) * (CornerPos.ofVec s.pos).vec a
        = R * Face.ofFrame f (signOfBool (boolOfSign u)) (signOfBool (boolOfSign v)) 1 a := by
          rw [hid.1 a]
      _ = s.pos a := (congrFun hpos_sc a).symm
  · have hodd : Odd n :=
      odd_of_zero_eq_gridCoord ((mem_gridCoord_of_dot_tangentV s).imp fun _ hk ↦ hse1.2 ▸ hk)
    rw [stickerToOrbit_of_singleEdge1 hn s hodd hse1]
    have hu_eq : R * signOfBool (boolOfSign u) = u := eq_mul_signOfBool_of_abs_eq hR hse1.1
    have hid := singleEdge_ofFrame_id1 f (boolOfSign u)
    refine Sticker.ext (funext fun a ↦ ?_) (by rw [orbitToSticker_singleEdge_norm, hid.2])
    rw [orbitToSticker_singleEdge_pos]
    calc R * (SingleEdgePos.ofVec (Face.ofFrame f (signOfBool (boolOfSign u)) 0 1)).vec a
        = R * Face.ofFrame f (signOfBool (boolOfSign u)) 0 1 a := by rw [hid.1 a]
      _ = Face.ofFrame f (R * signOfBool (boolOfSign u)) (R * 0) (R * 1) a := by
          have h := ofFrame_linear f (signOfBool (boolOfSign u)) 0 1 0 0 0 R 0 a
          simpa only [zero_mul, add_zero] using h
      _ = s.pos a := by rw [hu_eq, mul_zero, mul_one, ← hse1.2, ← hspos]
  · have hodd : Odd n :=
      odd_of_zero_eq_gridCoord ((mem_gridCoord_of_dot_tangentU s).imp fun _ hk ↦ hse2.1 ▸ hk)
    rw [stickerToOrbit_of_singleEdge2 hn s hodd hse2]
    have hv_eq : R * signOfBool (boolOfSign v) = v := eq_mul_signOfBool_of_abs_eq hR hse2.2
    have hid := singleEdge_ofFrame_id2 f (boolOfSign v)
    refine Sticker.ext (funext fun a ↦ ?_) (by rw [orbitToSticker_singleEdge_norm, hid.2])
    rw [orbitToSticker_singleEdge_pos]
    calc R * (SingleEdgePos.ofVec (Face.ofFrame f 0 (signOfBool (boolOfSign v)) 1)).vec a
        = R * Face.ofFrame f 0 (signOfBool (boolOfSign v)) 1 a := by rw [hid.1 a]
      _ = Face.ofFrame f (R * 0) (R * signOfBool (boolOfSign v)) (R * 1) a := by
          have h := ofFrame_linear f 0 (signOfBool (boolOfSign v)) 1 0 0 0 R 0 a
          simpa only [zero_mul, add_zero] using h
      _ = s.pos a := by rw [hv_eq, mul_zero, mul_one, ← hse2.1, ← hspos]
  · rw [stickerToOrbit_of_coupledEdge1 hn s hce1]
    have hd_eq := orbitDist_coupledSliceOfDist
      (mem_gridCoord_abs (mem_gridCoord_of_dot_tangentV s)) hce1.2.1 hce1.2.2
    have hu_eq : R * signOfBool (boolOfSign u) = u := eq_mul_signOfBool_of_abs_eq hR hce1.1
    have hv_eq : |v| * signOfBool (boolOfSign v) = v :=
      eq_mul_signOfBool_of_abs_eq hce1.2.1 rfl
    have hid := coupledEdge_ofFrame_id1 f (boolOfSign u) (boolOfSign v)
    refine Sticker.ext (funext fun a ↦ ?_) (by rw [orbitToSticker_coupledEdge_norm, hid.2.2])
    rw [orbitToSticker_coupledEdge_pos]
    calc R * (CoupledEdgePos.ofVecs _ _).outerVec a +
          orbitDist n (coupledSliceOfDist _ hce1.2.1 hce1.2.2).1.1 *
            (CoupledEdgePos.ofVecs _ _).innerVec a
        = R * Face.ofFrame f (signOfBool (boolOfSign u)) 0 1 a +
            |v| * Face.ofFrame f 0 (signOfBool (boolOfSign v)) 0 a := by
          rw [hid.1 a, hid.2.1 a, hd_eq]
      _ = Face.ofFrame f u v R a := by rw [ofFrame_linear]; simp [hu_eq, hv_eq]
      _ = s.pos a := (congrFun hspos a).symm
  · rw [stickerToOrbit_of_coupledEdge2 hn s hce2]
    have hd_eq := orbitDist_coupledSliceOfDist
      (mem_gridCoord_abs (mem_gridCoord_of_dot_tangentU s)) hce2.1 hce2.2.1
    have hu_eq : |u| * signOfBool (boolOfSign u) = u :=
      eq_mul_signOfBool_of_abs_eq hce2.1 rfl
    have hv_eq : R * signOfBool (boolOfSign v) = v := eq_mul_signOfBool_of_abs_eq hR hce2.2.2
    have hid := coupledEdge_ofFrame_id2 f (boolOfSign u) (boolOfSign v)
    refine Sticker.ext (funext fun a ↦ ?_) (by rw [orbitToSticker_coupledEdge_norm, hid.2.2])
    rw [orbitToSticker_coupledEdge_pos]
    calc R * (CoupledEdgePos.ofVecs _ _).outerVec a +
          orbitDist n (coupledSliceOfDist _ hce2.1 hce2.2.1).1.1 *
            (CoupledEdgePos.ofVecs _ _).innerVec a
        = R * Face.ofFrame f 0 (signOfBool (boolOfSign v)) 1 a +
            |u| * Face.ofFrame f (signOfBool (boolOfSign u)) 0 0 a := by
          rw [hid.1 a, hid.2.1 a, hd_eq]
      _ = Face.ofFrame f u v R a := by rw [ofFrame_linear]; simp [hu_eq, hv_eq]
      _ = s.pos a := (congrFun hspos a).symm
  · have hodd : Odd n :=
      odd_of_zero_eq_gridCoord ((mem_gridCoord_of_dot_tangentU s).imp fun _ hk ↦ hfc.1 ▸ hk)
    rw [stickerToOrbit_of_fixedCenter hn s hodd hfc]
    refine Sticker.ext (funext fun a ↦ ?_) (orbitToSticker_fixedCenter_norm hn hodd s.norm)
    rw [orbitToSticker_fixedCenter_pos]
    calc R * f.normalVec a = Face.ofFrame f 0 0 R a := by rw [ofFrame_def]; ring
      _ = Face.ofFrame f u v R a := by
          have hu0 : u = 0 := hfc.1
          have hv0 : v = 0 := hfc.2
          rw [hu0, hv0]
      _ = s.pos a := (congrFun hspos a).symm
  · rw [stickerToOrbit_of_centerCorner hn s hcc]
    have hd_eq := orbitDist_coupledSliceOfDist
      (mem_gridCoord_abs (mem_gridCoord_of_dot_tangentU s)) hcc.1 hcc.2.1
    have hu_eq : |u| * signOfBool (boolOfSign u) = u := eq_mul_signOfBool_of_abs_eq hcc.1 rfl
    have hv_pos : 0 < |v| := hcc.2.2 ▸ hcc.1
    have hv_eq : |u| * signOfBool (boolOfSign v) = v := by
      rw [hcc.2.2]; exact eq_mul_signOfBool_of_abs_eq hv_pos rfl
    have hq_eq : centerCornerQuadOfSigns u v =
        centerCornerQuadOfSigns (signOfBool (boolOfSign u)) (signOfBool (boolOfSign v)) := by
      calc centerCornerQuadOfSigns u v
          = centerCornerQuadOfSigns (|u| * signOfBool (boolOfSign u))
              (|u| * signOfBool (boolOfSign v)) := by rw [hu_eq, hv_eq]
        _ = centerCornerQuadOfSigns (signOfBool (boolOfSign u))
              (signOfBool (boolOfSign v)) := centerCornerQuad_scale hcc.1
    have hid := centerCorner_ofFrame_id f (boolOfSign u) (boolOfSign v)
    refine Sticker.ext (funext fun a ↦ ?_) (orbitToSticker_centerCorner_norm hn _ _)
    rw [orbitToSticker_centerCorner_pos]
    calc R * CenterCornerPos.outerVec (f, centerCornerQuadOfSigns u v) a +
          orbitDist n (coupledSliceOfDist _ hcc.1 hcc.2.1).1.1 *
            CenterCornerPos.innerVec (f, centerCornerQuadOfSigns u v) a
        = R * f.normalVec a + |u| * Face.ofFrame f (signOfBool (boolOfSign u))
            (signOfBool (boolOfSign v)) 0 a := by
          rw [hq_eq, hid.1 a, hid.2 a, hd_eq]
      _ = R * Face.ofFrame f 0 0 1 a + |u| * Face.ofFrame f (signOfBool (boolOfSign u))
            (signOfBool (boolOfSign v)) 0 a := by
          have hn0 : f.normalVec a = Face.ofFrame f 0 0 1 a := by rw [ofFrame_def]; ring
          rw [hn0]
      _ = Face.ofFrame f u v R a := by rw [ofFrame_linear]; simp [hu_eq, hv_eq]
      _ = s.pos a := (congrFun hspos a).symm
  · rcases hquad with hq0 | hq1 | hq2 | hq3
    · rw [stickerToOrbit_of_centerEdge0 hn s ⟨hu_lt, hv_lt, huv_ne, hq0.1, hq0.2⟩]
      have hu_lt' : u < R := by dsimp only [R, u, f]; have := abs_of_pos hq0.1; omega
      have hv_lt' : v < R := by dsimp only [R, v, f]; have := abs_of_nonneg hq0.2; omega
      have hi_eq := orbitDist_coupledSliceOfDist (mem_gridCoord_of_dot_tangentU s) hq0.1 hu_lt'
      have hj_eq := orbitDist_centerSliceOfDist (mem_gridCoord_of_dot_tangentV s) hq0.2 hv_lt'
      refine Sticker.ext (funext fun a ↦ ?_) (orbitToSticker_centerEdge_norm hn _ _)
      erw [orbitToSticker_centerEdge_pos]
      have hce := centerEdge_ofFrame_id f 0 a
      calc R * CenterEdgePos.outerVec (f, 0) a +
            orbitDist n (coupledSliceOfDist _ _ _).1.1 * CenterEdgePos.firstVec (f, 0) a +
            orbitDist n (centerSliceOfDist _ _ _).1.1 * CenterEdgePos.secondVec (f, 0) a
          = R * f.normalVec a + u * f.tangentU a + v * f.tangentV a := by
            rw [hce.1, hce.2.1, hce.2.2, hi_eq, hj_eq]
        _ = Face.ofFrame f u v R a := by rw [ofFrame_def]; ring
        _ = s.pos a := (congrFun hspos a).symm
    · rw [stickerToOrbit_of_centerEdge1 hn s ⟨hu_lt, hv_lt, huv_ne, hq1.1, hq1.2⟩]
      have hnv_pos : 0 < -v := by dsimp only [v, f]; omega
      have hnv_lt : -v < R := by dsimp only [R, v, f]; have := abs_of_neg hq1.2; omega
      have hu_lt' : u < R := by dsimp only [R, u, f]; have := abs_of_nonneg hq1.1; omega
      have hi_eq := orbitDist_coupledSliceOfDist
        (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentV s)) hnv_pos hnv_lt
      have hj_eq := orbitDist_centerSliceOfDist (mem_gridCoord_of_dot_tangentU s) hq1.1 hu_lt'
      refine Sticker.ext (funext fun a ↦ ?_) (orbitToSticker_centerEdge_norm hn _ _)
      erw [orbitToSticker_centerEdge_pos]
      have hce := centerEdge_ofFrame_id f 1 a
      calc R * CenterEdgePos.outerVec (f, 1) a +
            orbitDist n (coupledSliceOfDist _ _ _).1.1 * CenterEdgePos.firstVec (f, 1) a +
            orbitDist n (centerSliceOfDist _ _ _).1.1 * CenterEdgePos.secondVec (f, 1) a
          = R * f.normalVec a + (-v) * (-f.tangentV a) + u * f.tangentU a := by
            rw [hce.1, hce.2.1, hce.2.2, hi_eq, hj_eq]
        _ = Face.ofFrame f u v R a := by rw [ofFrame_def]; ring
        _ = s.pos a := (congrFun hspos a).symm
    · rw [stickerToOrbit_of_centerEdge2 hn s ⟨hu_lt, hv_lt, huv_ne, hq2.1, hq2.2⟩]
      have hnu_pos : 0 < -u := by dsimp only [u, f]; omega
      have hnv_nn : 0 ≤ -v := by dsimp only [v, f]; omega
      have hnu_lt : -u < R := by dsimp only [R, u, f]; have := abs_of_neg hq2.1; omega
      have hnv_lt : -v < R := by dsimp only [R, v, f]; have := abs_of_nonpos hq2.2; omega
      have hi_eq := orbitDist_coupledSliceOfDist
        (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentU s)) hnu_pos hnu_lt
      have hj_eq := orbitDist_centerSliceOfDist
        (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentV s)) hnv_nn hnv_lt
      refine Sticker.ext (funext fun a ↦ ?_) (orbitToSticker_centerEdge_norm hn _ _)
      erw [orbitToSticker_centerEdge_pos]
      have hce := centerEdge_ofFrame_id f 2 a
      calc R * CenterEdgePos.outerVec (f, 2) a +
            orbitDist n (coupledSliceOfDist _ _ _).1.1 * CenterEdgePos.firstVec (f, 2) a +
            orbitDist n (centerSliceOfDist _ _ _).1.1 * CenterEdgePos.secondVec (f, 2) a
          = R * f.normalVec a + (-u) * (-f.tangentU a) + (-v) * (-f.tangentV a) := by
            rw [hce.1, hce.2.1, hce.2.2, hi_eq, hj_eq]
        _ = Face.ofFrame f u v R a := by rw [ofFrame_def]; ring
        _ = s.pos a := (congrFun hspos a).symm
    · rw [stickerToOrbit_of_centerEdge3 hn s ⟨hu_lt, hv_lt, huv_ne, hq3.1, hq3.2⟩]
      have hv_lt' : v < R := by dsimp only [R, v, f]; have := abs_of_pos hq3.2; omega
      have hnu_nn : 0 ≤ -u := by dsimp only [u, f]; omega
      have hnu_lt : -u < R := by dsimp only [R, u, f]; have := abs_of_nonpos hq3.1; omega
      have hi_eq := orbitDist_coupledSliceOfDist (mem_gridCoord_of_dot_tangentV s) hq3.2 hv_lt'
      have hj_eq := orbitDist_centerSliceOfDist
        (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentU s)) hnu_nn hnu_lt
      refine Sticker.ext (funext fun a ↦ ?_) (orbitToSticker_centerEdge_norm hn _ _)
      erw [orbitToSticker_centerEdge_pos]
      have hce := centerEdge_ofFrame_id f 3 a
      calc R * CenterEdgePos.outerVec (f, 3) a +
            orbitDist n (coupledSliceOfDist _ _ _).1.1 * CenterEdgePos.firstVec (f, 3) a +
            orbitDist n (centerSliceOfDist _ _ _).1.1 * CenterEdgePos.secondVec (f, 3) a
          = R * f.normalVec a + v * f.tangentV a + (-u) * (-f.tangentU a) := by
            rw [hce.1, hce.2.1, hce.2.2, hi_eq, hj_eq]
        _ = Face.ofFrame f u v R a := by rw [ofFrame_def]; ring
        _ = s.pos a := (congrFun hspos a).symm

/-! ### Right Inverse: `stickerToOrbit (orbitToSticker x) = x` -/

private lemma corner_dot_uv (s : CornerSticker) :
    |Face.dot s.1.vec (cornerStickerFace s).tangentU| = 1 ∧
      |Face.dot s.1.vec (cornerStickerFace s).tangentV| = 1 := by
  rcases s with ⟨⟨bx, by_, bz⟩, o⟩
  cases bx
  all_goals cases by_
  all_goals cases bz
  all_goals fin_cases o
  all_goals decide

private lemma singleEdge_dot_uv (s : SingleEdgeSticker) :
    (|Face.dot s.1.vec (singleEdgeStickerFace s).tangentU| = 1 ∧
      Face.dot s.1.vec (singleEdgeStickerFace s).tangentV = 0) ∨
    (Face.dot s.1.vec (singleEdgeStickerFace s).tangentU = 0 ∧
      |Face.dot s.1.vec (singleEdgeStickerFace s).tangentV| = 1) := by
  rcases s with ⟨⟨a₀, b₁, b₂⟩, o⟩
  cases a₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals decide

private lemma coupledEdge_dot_uv (s : CoupledEdgeSticker) :
    (|Face.dot s.1.outerVec (coupledEdgeStickerFace s).tangentU| = 1 ∧
      Face.dot s.1.innerVec (coupledEdgeStickerFace s).tangentU = 0 ∧
      Face.dot s.1.outerVec (coupledEdgeStickerFace s).tangentV = 0 ∧
      |Face.dot s.1.innerVec (coupledEdgeStickerFace s).tangentV| = 1) ∨
    (Face.dot s.1.outerVec (coupledEdgeStickerFace s).tangentU = 0 ∧
      |Face.dot s.1.innerVec (coupledEdgeStickerFace s).tangentU| = 1 ∧
      |Face.dot s.1.outerVec (coupledEdgeStickerFace s).tangentV| = 1 ∧
      Face.dot s.1.innerVec (coupledEdgeStickerFace s).tangentV = 0) := by
  rcases s with ⟨⟨a₀, b₀, b₁, b₂⟩, o⟩
  cases a₀
  all_goals cases b₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals decide

private lemma centerCorner_dot_uv (p : CenterCornerPos) :
    Face.dot p.outerVec p.1.tangentU = 0 ∧ Face.dot p.outerVec p.1.tangentV = 0 ∧
      |Face.dot p.innerVec p.1.tangentU| = 1 ∧ |Face.dot p.innerVec p.1.tangentV| = 1 := by
  rcases p with ⟨f, q⟩
  cases f
  all_goals fin_cases q
  all_goals decide

private lemma centerEdge_dot_uv (q : CenterEdgePos) :
    Face.dot q.outerVec q.1.tangentU = 0 ∧ Face.dot q.outerVec q.1.tangentV = 0 ∧
    (match q.2 with
    | 0 => Face.dot q.firstVec q.1.tangentU = 1 ∧ Face.dot q.secondVec q.1.tangentU = 0 ∧
        Face.dot q.firstVec q.1.tangentV = 0 ∧ Face.dot q.secondVec q.1.tangentV = 1
    | 1 => Face.dot q.firstVec q.1.tangentU = 0 ∧ Face.dot q.secondVec q.1.tangentU = 1 ∧
        Face.dot q.firstVec q.1.tangentV = -1 ∧ Face.dot q.secondVec q.1.tangentV = 0
    | 2 => Face.dot q.firstVec q.1.tangentU = -1 ∧ Face.dot q.secondVec q.1.tangentU = 0 ∧
        Face.dot q.firstVec q.1.tangentV = 0 ∧ Face.dot q.secondVec q.1.tangentV = -1
    | 3 => Face.dot q.firstVec q.1.tangentU = 0 ∧ Face.dot q.secondVec q.1.tangentU = -1 ∧
        Face.dot q.firstVec q.1.tangentV = 1 ∧ Face.dot q.secondVec q.1.tangentV = 0) := by
  rcases q with ⟨f, r⟩
  cases f
  all_goals fin_cases r
  all_goals exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma dot_def (u v : Axis → ℤ) :
    Face.dot u v = u .x * v .x + u .y * v .y + u .z * v .z := rfl

private lemma dot_linear (c₁ c₂ : ℤ) (v₁ v₂ w : Axis → ℤ) :
    Face.dot (fun a ↦ c₁ * v₁ a + c₂ * v₂ a) w = c₁ * Face.dot v₁ w + c₂ * Face.dot v₂ w := by
  rw [dot_def, dot_def, dot_def]; ring

private lemma dot_linear3 (c₁ c₂ c₃ : ℤ) (v₁ v₂ v₃ w : Axis → ℤ) :
    Face.dot (fun a ↦ c₁ * v₁ a + c₂ * v₂ a + c₃ * v₃ a) w =
      c₁ * Face.dot v₁ w + c₂ * Face.dot v₂ w + c₃ * Face.dot v₃ w := by
  rw [dot_def, dot_def, dot_def, dot_def]; ring

private lemma dot_scale (c : ℤ) (v w : Axis → ℤ) :
    Face.dot (fun a ↦ c * v a) w = c * Face.dot v w := by
  rw [dot_def, dot_def]; ring

private lemma corner_ofVec_eq_self (s : CornerSticker) :
    CornerPos.ofVec s.1.vec = s.1 :=
  CornerPos.ofVec_vec s.1

private lemma singleEdge_ofVec_recon (s : SingleEdgeSticker) :
    let f := singleEdgeStickerFace s
    let u := Face.dot s.1.vec f.tangentU
    let v := Face.dot s.1.vec f.tangentV
    (v = 0 → SingleEdgePos.ofVec (Face.ofFrame f (signOfBool (boolOfSign u)) 0 1) = s.1) ∧
    (u = 0 → SingleEdgePos.ofVec (Face.ofFrame f 0 (signOfBool (boolOfSign v)) 1) = s.1) := by
  rcases s with ⟨⟨a₀, b₁, b₂⟩, o⟩
  cases a₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals exact ⟨fun h ↦ by first | exact absurd h (by decide) | decide,
    fun h ↦ by first | exact absurd h (by decide) | decide⟩

private lemma coupledEdge_ofVecs_recon (s : CoupledEdgeSticker) :
    let f := coupledEdgeStickerFace s
    let u₁ := Face.dot s.1.outerVec f.tangentU
    let v₁ := Face.dot s.1.outerVec f.tangentV
    let u₂ := Face.dot s.1.innerVec f.tangentU
    let v₂ := Face.dot s.1.innerVec f.tangentV
    (v₁ = 0 → CoupledEdgePos.ofVecs
      (Face.ofFrame f (signOfBool (boolOfSign u₁)) 0 1)
      (Face.ofFrame f 0 (signOfBool (boolOfSign v₂)) 0) = s.1) ∧
    (u₁ = 0 → CoupledEdgePos.ofVecs
      (Face.ofFrame f 0 (signOfBool (boolOfSign v₁)) 1)
      (Face.ofFrame f (signOfBool (boolOfSign u₂)) 0 0) = s.1) := by
  rcases s with ⟨⟨a₀, b₀, b₁, b₂⟩, o⟩
  cases a₀
  all_goals cases b₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals exact ⟨fun h ↦ by first | exact absurd h (by decide) | decide,
    fun h ↦ by first | exact absurd h (by decide) | decide⟩

private lemma centerCorner_quad_recon (p : CenterCornerPos) :
    centerCornerQuadOfSigns (Face.dot p.innerVec p.1.tangentU)
      (Face.dot p.innerVec p.1.tangentV) = p.2 := by
  rcases p with ⟨f, q⟩
  cases f
  all_goals fin_cases q
  all_goals rfl

private lemma cornerStickerFace_axis (s : CornerSticker) :
    (cornerStickerFace s).axis = s.1.stickerAxis s.2 := by
  rcases s with ⟨⟨bx, by_, bz⟩, o⟩
  cases bx
  all_goals cases by_
  all_goals cases bz
  all_goals fin_cases o
  all_goals rfl

private lemma coupledSliceOfDist_eq_of_eq {n : ℕ} {d : ℤ}
    {hgrid : ∃ k : Fin n, d = gridCoord n k} {hpos : 0 < d} {hlt : d < (n : ℤ) - 1}
    {i : CoupledSliceIdx n} (hd : d = orbitDist n i.1.1) :
    coupledSliceOfDist hgrid hpos hlt = i := by
  apply Subtype.ext; apply Fin.ext; apply orbitDist_inj
  rw [orbitDist_coupledSliceOfDist, hd]

private lemma centerSliceOfDist_eq_of_eq {n : ℕ} {d : ℤ}
    {hgrid : ∃ k : Fin n, d = gridCoord n k} {hnn : 0 ≤ d} {hlt : d < (n : ℤ) - 1}
    {j : CenterSliceIdx n} (hd : d = orbitDist n j.1.1) :
    centerSliceOfDist hgrid hnn hlt = j := by
  apply Subtype.ext; apply Fin.ext; apply orbitDist_inj
  rw [orbitDist_centerSliceOfDist, hd]

theorem stickerToOrbit_orbitToSticker {n : ℕ} (hn : 2 ≤ n) (x : OrbitSticker n) :
    stickerToOrbit hn (orbitToSticker hn x) = x := by
  let R : ℤ := (n : ℤ) - 1
  have hR : 0 < R := by dsimp only [R]; omega
  cases x with
  | corner s =>
    have huv := corner_dot_uv s
    have hu : |Face.dot (orbitToSticker hn (.corner s)).pos
        (orbitToSticker hn (.corner s)).norm.tangentU| = R := by
      rw [orbitToSticker_corner_pos, orbitToSticker_corner_norm, dot_scale, abs_mul,
        abs_of_pos hR, huv.1, mul_one]
    have hv : |Face.dot (orbitToSticker hn (.corner s)).pos
        (orbitToSticker hn (.corner s)).norm.tangentV| = R := by
      rw [orbitToSticker_corner_pos, orbitToSticker_corner_norm, dot_scale, abs_mul,
        abs_of_pos hR, huv.2, mul_one]
    rw [stickerToOrbit_of_corner hn _ ⟨hu, hv⟩, orbitToSticker_corner_pos,
      orbitToSticker_corner_norm, corner_ofVec_scale hR, corner_ofVec_eq_self,
      cornerStickerFace_axis, CornerPos.orientOfAxis_stickerAxis]
  | singleEdge hodd s =>
    have huv := singleEdge_dot_uv s
    have hrec := singleEdge_ofVec_recon s
    have hor : s.1.orientOfAxis (singleEdgeStickerFace s).axis = s.2 :=
      SingleEdgePos.orientOfAxis_face s
    rcases huv with ⟨hu1, hv0⟩ | ⟨hu0, hv1⟩
    · have hu : |Face.dot (orbitToSticker hn (.singleEdge hodd s)).pos
          (orbitToSticker hn (.singleEdge hodd s)).norm.tangentU| = R := by
        rw [orbitToSticker_singleEdge_pos, orbitToSticker_singleEdge_norm, dot_scale, abs_mul,
          abs_of_pos hR, hu1, mul_one]
      have hv : Face.dot (orbitToSticker hn (.singleEdge hodd s)).pos
          (orbitToSticker hn (.singleEdge hodd s)).norm.tangentV = 0 := by
        rw [orbitToSticker_singleEdge_pos, orbitToSticker_singleEdge_norm, dot_scale, hv0,
          mul_zero]
      rw [stickerToOrbit_of_singleEdge1 hn _ hodd ⟨hu, hv⟩]
      have hu_sgn : boolOfSign (Face.dot (orbitToSticker hn (.singleEdge hodd s)).pos
          (singleEdgeStickerFace s).tangentU) =
          boolOfSign (Face.dot s.1.vec (singleEdgeStickerFace s).tangentU) := by
        rw [orbitToSticker_singleEdge_pos, dot_scale]
        exact boolOfSign_mul_pos hR
      rw [orbitToSticker_singleEdge_norm, hu_sgn, hrec.1 hv0]
      exact congrArg (OrbitSticker.singleEdge _) (Prod.ext rfl hor)
    · have hu : Face.dot (orbitToSticker hn (.singleEdge hodd s)).pos
          (orbitToSticker hn (.singleEdge hodd s)).norm.tangentU = 0 := by
        rw [orbitToSticker_singleEdge_pos, orbitToSticker_singleEdge_norm, dot_scale, hu0,
          mul_zero]
      have hv : |Face.dot (orbitToSticker hn (.singleEdge hodd s)).pos
          (orbitToSticker hn (.singleEdge hodd s)).norm.tangentV| = R := by
        rw [orbitToSticker_singleEdge_pos, orbitToSticker_singleEdge_norm, dot_scale, abs_mul,
          abs_of_pos hR, hv1, mul_one]
      rw [stickerToOrbit_of_singleEdge2 hn _ hodd ⟨hu, hv⟩]
      have hv_sgn : boolOfSign (Face.dot (orbitToSticker hn (.singleEdge hodd s)).pos
          (singleEdgeStickerFace s).tangentV) =
          boolOfSign (Face.dot s.1.vec (singleEdgeStickerFace s).tangentV) := by
        rw [orbitToSticker_singleEdge_pos, dot_scale]
        exact boolOfSign_mul_pos hR
      rw [orbitToSticker_singleEdge_norm, hv_sgn, hrec.2 hu0]
      exact congrArg (OrbitSticker.singleEdge _) (Prod.ext rfl hor)
  | coupledEdge i s =>
    have hd_pos : 0 < orbitDist n i.1.1 := orbitDist_coupledSlice_pos i
    have hd_lt : orbitDist n i.1.1 < R := orbitDist_coupledSlice_lt i
    have huv := coupledEdge_dot_uv s
    have hrec := coupledEdge_ofVecs_recon s
    have hor : s.1.orientOfAxis (coupledEdgeStickerFace s).axis = s.2 :=
      CoupledEdgePos.orientOfAxis_face s
    rcases huv with ⟨hu1, hu2, hv1, hv2⟩ | ⟨hu1, hu2, hv1, hv2⟩
    · have hu : |Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (orbitToSticker hn (.coupledEdge i s)).norm.tangentU| = R := by
        rw [orbitToSticker_coupledEdge_pos, orbitToSticker_coupledEdge_norm, dot_linear, hu2,
          mul_zero, add_zero, abs_mul, abs_of_pos hR, hu1, mul_one]
      have hv_eq : Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (coupledEdgeStickerFace s).tangentV =
          orbitDist n i.1.1 * Face.dot s.1.innerVec (coupledEdgeStickerFace s).tangentV := by
        rw [orbitToSticker_coupledEdge_pos, dot_linear, hv1, mul_zero, zero_add]
      have hv_abs : |Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (orbitToSticker hn (.coupledEdge i s)).norm.tangentV| = orbitDist n i.1.1 := by
        rw [orbitToSticker_coupledEdge_norm, hv_eq, abs_mul, abs_of_pos hd_pos, hv2, mul_one]
      have hv_pos : 0 < |Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (orbitToSticker hn (.coupledEdge i s)).norm.tangentV| := hv_abs ▸ hd_pos
      have hv_lt : |Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (orbitToSticker hn (.coupledEdge i s)).norm.tangentV| < R := hv_abs ▸ hd_lt
      rw [stickerToOrbit_of_coupledEdge1 hn _ ⟨hu, hv_pos, hv_lt⟩]
      have hi_eq : coupledSliceOfDist
          (mem_gridCoord_abs (mem_gridCoord_of_dot_tangentV (orbitToSticker hn (.coupledEdge i s))))
          hv_pos hv_lt = i := by
        apply Subtype.ext; apply Fin.ext; apply orbitDist_inj
        rw [orbitDist_coupledSliceOfDist _ hv_pos hv_lt, hv_abs]
      have hu_sgn : boolOfSign (Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (coupledEdgeStickerFace s).tangentU) =
          boolOfSign (Face.dot s.1.outerVec (coupledEdgeStickerFace s).tangentU) := by
        rw [orbitToSticker_coupledEdge_pos, dot_linear, hu2, mul_zero, add_zero]
        exact boolOfSign_mul_pos hR
      have hv_sgn : boolOfSign (Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (coupledEdgeStickerFace s).tangentV) =
          boolOfSign (Face.dot s.1.innerVec (coupledEdgeStickerFace s).tangentV) := by
        rw [hv_eq]; exact boolOfSign_mul_pos hd_pos
      rw [hi_eq, orbitToSticker_coupledEdge_norm, hu_sgn, hv_sgn, hrec.1 hv1]
      exact congrArg (OrbitSticker.coupledEdge _) (Prod.ext rfl hor)
    · have hu_eq : Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (coupledEdgeStickerFace s).tangentU =
          orbitDist n i.1.1 * Face.dot s.1.innerVec (coupledEdgeStickerFace s).tangentU := by
        rw [orbitToSticker_coupledEdge_pos, dot_linear, hu1, mul_zero, zero_add]
      have hu_abs : |Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (orbitToSticker hn (.coupledEdge i s)).norm.tangentU| = orbitDist n i.1.1 := by
        rw [orbitToSticker_coupledEdge_norm, hu_eq, abs_mul, abs_of_pos hd_pos, hu2, mul_one]
      have hu_pos : 0 < |Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (orbitToSticker hn (.coupledEdge i s)).norm.tangentU| := hu_abs ▸ hd_pos
      have hu_lt : |Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (orbitToSticker hn (.coupledEdge i s)).norm.tangentU| < R := hu_abs ▸ hd_lt
      have hv : |Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (orbitToSticker hn (.coupledEdge i s)).norm.tangentV| = R := by
        rw [orbitToSticker_coupledEdge_pos, orbitToSticker_coupledEdge_norm, dot_linear, hv2,
          mul_zero, add_zero, abs_mul, abs_of_pos hR, hv1, mul_one]
      rw [stickerToOrbit_of_coupledEdge2 hn _ ⟨hu_pos, hu_lt, hv⟩]
      have hi_eq : coupledSliceOfDist
          (mem_gridCoord_abs (mem_gridCoord_of_dot_tangentU (orbitToSticker hn (.coupledEdge i s))))
          hu_pos hu_lt = i := by
        apply Subtype.ext; apply Fin.ext; apply orbitDist_inj
        rw [orbitDist_coupledSliceOfDist _ hu_pos hu_lt, hu_abs]
      have hu_sgn : boolOfSign (Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (coupledEdgeStickerFace s).tangentU) =
          boolOfSign (Face.dot s.1.innerVec (coupledEdgeStickerFace s).tangentU) := by
        rw [hu_eq]; exact boolOfSign_mul_pos hd_pos
      have hv_sgn : boolOfSign (Face.dot (orbitToSticker hn (.coupledEdge i s)).pos
          (coupledEdgeStickerFace s).tangentV) =
          boolOfSign (Face.dot s.1.outerVec (coupledEdgeStickerFace s).tangentV) := by
        rw [orbitToSticker_coupledEdge_pos, dot_linear, hv2, mul_zero, add_zero]
        exact boolOfSign_mul_pos hR
      rw [hi_eq, orbitToSticker_coupledEdge_norm, hu_sgn, hv_sgn, hrec.2 hu1]
      exact congrArg (OrbitSticker.coupledEdge _) (Prod.ext rfl hor)
  | centerCorner i p =>
    have hd_pos : 0 < orbitDist n i.1.1 := orbitDist_coupledSlice_pos i
    have hd_lt : orbitDist n i.1.1 < R := orbitDist_coupledSlice_lt i
    have huv := centerCorner_dot_uv p
    have hu_eq : Face.dot (orbitToSticker hn (.centerCorner i p)).pos
        (orbitToSticker hn (.centerCorner i p)).norm.tangentU =
        orbitDist n i.1.1 * Face.dot p.innerVec p.1.tangentU := by
      rw [orbitToSticker_centerCorner_pos, orbitToSticker_centerCorner_norm, dot_linear, huv.1,
        mul_zero, zero_add]
    have hv_eq : Face.dot (orbitToSticker hn (.centerCorner i p)).pos
        (orbitToSticker hn (.centerCorner i p)).norm.tangentV =
        orbitDist n i.1.1 * Face.dot p.innerVec p.1.tangentV := by
      rw [orbitToSticker_centerCorner_pos, orbitToSticker_centerCorner_norm, dot_linear, huv.2.1,
        mul_zero, zero_add]
    have hu_abs : |Face.dot (orbitToSticker hn (.centerCorner i p)).pos
        (orbitToSticker hn (.centerCorner i p)).norm.tangentU| = orbitDist n i.1.1 := by
      rw [hu_eq, abs_mul, abs_of_pos hd_pos, huv.2.2.1, mul_one]
    have hv_abs : |Face.dot (orbitToSticker hn (.centerCorner i p)).pos
        (orbitToSticker hn (.centerCorner i p)).norm.tangentV| = orbitDist n i.1.1 := by
      rw [hv_eq, abs_mul, abs_of_pos hd_pos, huv.2.2.2, mul_one]
    have hcc : 0 < |Face.dot (orbitToSticker hn (.centerCorner i p)).pos
          (orbitToSticker hn (.centerCorner i p)).norm.tangentU| ∧
        |Face.dot (orbitToSticker hn (.centerCorner i p)).pos
          (orbitToSticker hn (.centerCorner i p)).norm.tangentU| < R ∧
        |Face.dot (orbitToSticker hn (.centerCorner i p)).pos
          (orbitToSticker hn (.centerCorner i p)).norm.tangentU| =
        |Face.dot (orbitToSticker hn (.centerCorner i p)).pos
          (orbitToSticker hn (.centerCorner i p)).norm.tangentV| :=
      ⟨hu_abs ▸ hd_pos, hu_abs ▸ hd_lt, hu_abs.trans hv_abs.symm⟩
    rw [stickerToOrbit_of_centerCorner hn _ hcc]
    have hi_eq : coupledSliceOfDist
        (mem_gridCoord_abs (mem_gridCoord_of_dot_tangentU (orbitToSticker hn (.centerCorner i p))))
        hcc.1 hcc.2.1 = i := by
      apply Subtype.ext; apply Fin.ext; apply orbitDist_inj
      rw [orbitDist_coupledSliceOfDist _ hcc.1 hcc.2.1, hu_abs]
    have hq_eq : centerCornerQuadOfSigns
        (Face.dot (orbitToSticker hn (.centerCorner i p)).pos
          (orbitToSticker hn (.centerCorner i p)).norm.tangentU)
        (Face.dot (orbitToSticker hn (.centerCorner i p)).pos
          (orbitToSticker hn (.centerCorner i p)).norm.tangentV) = p.2 := by
      rw [hu_eq, hv_eq]
      have hpos_eq : ∀ y : ℤ, (0 < orbitDist n i.1.1 * y) ↔ (0 < y) :=
        fun y ↦ mul_pos_iff_of_pos_left hd_pos
      have hquad : centerCornerQuadOfSigns (orbitDist n i.1.1 * Face.dot p.innerVec p.1.tangentU)
          (orbitDist n i.1.1 * Face.dot p.innerVec p.1.tangentV) =
          centerCornerQuadOfSigns (Face.dot p.innerVec p.1.tangentU)
            (Face.dot p.innerVec p.1.tangentV) := by
        change (if 0 < orbitDist n i.1.1 * Face.dot p.innerVec p.1.tangentU then
            if 0 < orbitDist n i.1.1 * Face.dot p.innerVec p.1.tangentV then 0 else 1
          else if 0 < orbitDist n i.1.1 * Face.dot p.innerVec p.1.tangentV then 3 else 2) =
          if 0 < Face.dot p.innerVec p.1.tangentU then
            if 0 < Face.dot p.innerVec p.1.tangentV then 0 else 1
          else if 0 < Face.dot p.innerVec p.1.tangentV then 3 else 2
        simp [hpos_eq]
      rw [hquad, centerCorner_quad_recon]
    rw [hi_eq, hq_eq, orbitToSticker_centerCorner_norm]
  | fixedCenter hodd f =>
    have hu : Face.dot (orbitToSticker hn (.fixedCenter hodd f)).pos
        (orbitToSticker hn (.fixedCenter hodd f)).norm.tangentU = 0 := by
      rw [orbitToSticker_fixedCenter_pos, orbitToSticker_fixedCenter_norm, dot_scale]
      have : Face.dot f.normalVec f.tangentU = 0 := by
        cases f
        all_goals decide
      rw [this, mul_zero]
    have hv : Face.dot (orbitToSticker hn (.fixedCenter hodd f)).pos
        (orbitToSticker hn (.fixedCenter hodd f)).norm.tangentV = 0 := by
      rw [orbitToSticker_fixedCenter_pos, orbitToSticker_fixedCenter_norm, dot_scale]
      have : Face.dot f.normalVec f.tangentV = 0 := by
        cases f
        all_goals decide
      rw [this, mul_zero]
    rw [stickerToOrbit_of_fixedCenter hn _ hodd ⟨hu, hv⟩, orbitToSticker_fixedCenter_norm]
  | centerEdge p q =>
    rcases q with ⟨f, r⟩
    have hi_pos : 0 < orbitDist n p.1.1.1.1 := orbitDist_coupledSlice_pos p.1.1
    have hi_lt : orbitDist n p.1.1.1.1 < R := orbitDist_coupledSlice_lt p.1.1
    have hj_nn : 0 ≤ orbitDist n p.1.2.1.1 := orbitDist_centerSlice_nonneg p.1.2
    have hj_lt : orbitDist n p.1.2.1.1 < R := orbitDist_centerSlice_lt p.1.2
    have hij : orbitDist n p.1.1.1.1 ≠ orbitDist n p.1.2.1.1 := orbitDist_centerEdge_ne p
    have huv := centerEdge_dot_uv (f, r)
    have hdotU : Face.dot (orbitToSticker hn (.centerEdge p (f, r))).pos f.tangentU =
        orbitDist n p.1.1.1.1 * Face.dot (CenterEdgePos.firstVec (f, r)) f.tangentU +
        orbitDist n p.1.2.1.1 * Face.dot (CenterEdgePos.secondVec (f, r)) f.tangentU := by
      rw [orbitToSticker_centerEdge_pos, dot_linear3, huv.1, mul_zero, zero_add]
    have hdotV : Face.dot (orbitToSticker hn (.centerEdge p (f, r))).pos f.tangentV =
        orbitDist n p.1.1.1.1 * Face.dot (CenterEdgePos.firstVec (f, r)) f.tangentV +
        orbitDist n p.1.2.1.1 * Face.dot (CenterEdgePos.secondVec (f, r)) f.tangentV := by
      rw [orbitToSticker_centerEdge_pos, dot_linear3, huv.2.1, mul_zero, zero_add]
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
      rcases r with ⟨r, hr⟩
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      all_goals simp
    rcases hr with rfl | rfl | rfl | rfl
    · have h1 := huv.2.2
      have hu : Face.dot (orbitToSticker hn (.centerEdge p (f, 0))).pos
          (orbitToSticker hn (.centerEdge p (f, 0))).norm.tangentU =
          orbitDist n p.1.1.1.1 := by
        rw [orbitToSticker_centerEdge_norm, hdotU, h1.1, h1.2.1, mul_one, mul_zero, add_zero]
      have hv : Face.dot (orbitToSticker hn (.centerEdge p (f, 0))).pos
          (orbitToSticker hn (.centerEdge p (f, 0))).norm.tangentV =
          orbitDist n p.1.2.1.1 := by
        rw [orbitToSticker_centerEdge_norm, hdotV, h1.2.2.1, h1.2.2.2, mul_zero, zero_add, mul_one]
      have hua : |Face.dot (orbitToSticker hn (.centerEdge p (f, 0))).pos
          (orbitToSticker hn (.centerEdge p (f, 0))).norm.tangentU| = orbitDist n p.1.1.1.1 := by
        rw [hu, abs_of_pos hi_pos]
      have hva : |Face.dot (orbitToSticker hn (.centerEdge p (f, 0))).pos
          (orbitToSticker hn (.centerEdge p (f, 0))).norm.tangentV| = orbitDist n p.1.2.1.1 := by
        rw [hv, abs_of_nonneg hj_nn]
      rw [stickerToOrbit_of_centerEdge0 hn _
        ⟨by rw [hua]; exact hi_lt, by rw [hva]; exact hj_lt,
          fun h ↦ hij (by rw [← hua, ← hva, h]),
          by rw [hu]; exact hi_pos, by rw [hv]; exact hj_nn⟩]
      exact congrArg₂ OrbitSticker.centerEdge
        (Subtype.ext (Prod.ext (coupledSliceOfDist_eq_of_eq hu) (centerSliceOfDist_eq_of_eq hv)))
        (Prod.ext (orbitToSticker_centerEdge_norm hn _ _) rfl)
    · have h1 := huv.2.2
      have hu : Face.dot (orbitToSticker hn (.centerEdge p (f, 1))).pos
          (orbitToSticker hn (.centerEdge p (f, 1))).norm.tangentU =
          orbitDist n p.1.2.1.1 := by
        rw [orbitToSticker_centerEdge_norm, hdotU, h1.1, h1.2.1, mul_zero, zero_add, mul_one]
      have hv : Face.dot (orbitToSticker hn (.centerEdge p (f, 1))).pos
          (orbitToSticker hn (.centerEdge p (f, 1))).norm.tangentV =
          -orbitDist n p.1.1.1.1 := by
        rw [orbitToSticker_centerEdge_norm, hdotV, h1.2.2.1, h1.2.2.2, mul_neg_one, mul_zero,
          add_zero]
      have hua : |Face.dot (orbitToSticker hn (.centerEdge p (f, 1))).pos
          (orbitToSticker hn (.centerEdge p (f, 1))).norm.tangentU| = orbitDist n p.1.2.1.1 := by
        rw [hu, abs_of_nonneg hj_nn]
      have hva : |Face.dot (orbitToSticker hn (.centerEdge p (f, 1))).pos
          (orbitToSticker hn (.centerEdge p (f, 1))).norm.tangentV| = orbitDist n p.1.1.1.1 := by
        rw [hv, abs_neg, abs_of_pos hi_pos]
      rw [stickerToOrbit_of_centerEdge1 hn _
        ⟨by rw [hua]; exact hj_lt, by rw [hva]; exact hi_lt,
          fun h ↦ hij.symm (by rw [← hua, ← hva, h]),
          by rw [hu]; exact hj_nn, by rw [hv]; exact neg_lt_zero.mpr hi_pos⟩]
      exact congrArg₂ OrbitSticker.centerEdge (Subtype.ext (Prod.ext
        (coupledSliceOfDist_eq_of_eq (by rw [hv, neg_neg])) (centerSliceOfDist_eq_of_eq hu)))
        (Prod.ext (orbitToSticker_centerEdge_norm hn _ _) rfl)
    · have h1 := huv.2.2
      have hu : Face.dot (orbitToSticker hn (.centerEdge p (f, 2))).pos
          (orbitToSticker hn (.centerEdge p (f, 2))).norm.tangentU =
          -orbitDist n p.1.1.1.1 := by
        rw [orbitToSticker_centerEdge_norm, hdotU, h1.1, h1.2.1, mul_neg_one, mul_zero, add_zero]
      have hv : Face.dot (orbitToSticker hn (.centerEdge p (f, 2))).pos
          (orbitToSticker hn (.centerEdge p (f, 2))).norm.tangentV =
          -orbitDist n p.1.2.1.1 := by
        rw [orbitToSticker_centerEdge_norm, hdotV, h1.2.2.1, h1.2.2.2, mul_zero, zero_add,
          mul_neg_one]
      have hua : |Face.dot (orbitToSticker hn (.centerEdge p (f, 2))).pos
          (orbitToSticker hn (.centerEdge p (f, 2))).norm.tangentU| = orbitDist n p.1.1.1.1 := by
        rw [hu, abs_neg, abs_of_pos hi_pos]
      have hva : |Face.dot (orbitToSticker hn (.centerEdge p (f, 2))).pos
          (orbitToSticker hn (.centerEdge p (f, 2))).norm.tangentV| = orbitDist n p.1.2.1.1 := by
        rw [hv, abs_neg, abs_of_nonneg hj_nn]
      rw [stickerToOrbit_of_centerEdge2 hn _
        ⟨by rw [hua]; exact hi_lt, by rw [hva]; exact hj_lt,
          fun h ↦ hij (by rw [← hua, ← hva, h]),
          by rw [hu]; exact neg_lt_zero.mpr hi_pos, by rw [hv]; exact neg_nonpos.mpr hj_nn⟩]
      exact congrArg₂ OrbitSticker.centerEdge (Subtype.ext (Prod.ext
        (coupledSliceOfDist_eq_of_eq (by rw [hu, neg_neg]))
        (centerSliceOfDist_eq_of_eq (by rw [hv, neg_neg]))))
        (Prod.ext (orbitToSticker_centerEdge_norm hn _ _) rfl)
    · have h1 := huv.2.2
      have hu : Face.dot (orbitToSticker hn (.centerEdge p (f, 3))).pos
          (orbitToSticker hn (.centerEdge p (f, 3))).norm.tangentU =
          -orbitDist n p.1.2.1.1 := by
        rw [orbitToSticker_centerEdge_norm, hdotU, h1.1, h1.2.1, mul_zero, zero_add, mul_neg_one]
      have hv : Face.dot (orbitToSticker hn (.centerEdge p (f, 3))).pos
          (orbitToSticker hn (.centerEdge p (f, 3))).norm.tangentV =
          orbitDist n p.1.1.1.1 := by
        rw [orbitToSticker_centerEdge_norm, hdotV, h1.2.2.1, h1.2.2.2, mul_one, mul_zero, add_zero]
      have hua : |Face.dot (orbitToSticker hn (.centerEdge p (f, 3))).pos
          (orbitToSticker hn (.centerEdge p (f, 3))).norm.tangentU| = orbitDist n p.1.2.1.1 := by
        rw [hu, abs_neg, abs_of_nonneg hj_nn]
      have hva : |Face.dot (orbitToSticker hn (.centerEdge p (f, 3))).pos
          (orbitToSticker hn (.centerEdge p (f, 3))).norm.tangentV| = orbitDist n p.1.1.1.1 := by
        rw [hv, abs_of_pos hi_pos]
      rw [stickerToOrbit_of_centerEdge3 hn _
        ⟨by rw [hua]; exact hj_lt, by rw [hva]; exact hi_lt,
          fun h ↦ hij.symm (by rw [← hua, ← hva, h]),
          by rw [hu]; exact neg_nonpos.mpr hj_nn, by rw [hv]; exact hi_pos⟩]
      exact congrArg₂ OrbitSticker.centerEdge (Subtype.ext (Prod.ext
        (coupledSliceOfDist_eq_of_eq hv) (centerSliceOfDist_eq_of_eq (by rw [hu, neg_neg]))))
        (Prod.ext (orbitToSticker_centerEdge_norm hn _ _) rfl)

/-! ### Partition Equivalence `orbitEquiv` and Conjugation Isomorphism `orbitPermEquiv` -/

/-- Bijective partition identifying `OrbitSticker n` with `Sticker n` for `2 ≤ n`. -/
def orbitEquiv {n : ℕ} (hn : 2 ≤ n) : OrbitSticker n ≃ Sticker n where
  toFun := orbitToSticker hn
  invFun := stickerToOrbit hn
  left_inv := stickerToOrbit_orbitToSticker hn
  right_inv := orbitToSticker_stickerToOrbit hn

@[simp, grind =]
theorem orbitEquiv_apply {n : ℕ} (hn : 2 ≤ n) (x : OrbitSticker n) :
    orbitEquiv hn x = orbitToSticker hn x := by
  rfl

@[simp, grind =]
theorem orbitEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n) (s : Sticker n) :
    (orbitEquiv hn).symm s = stickerToOrbit hn s := by
  rfl

/-- Group isomorphism conjugating `Equiv.Perm (OrbitSticker n)` to `Equiv.Perm (Sticker n)`. -/
def orbitPermEquiv {n : ℕ} (hn : 2 ≤ n) :
    Equiv.Perm (OrbitSticker n) ≃* Equiv.Perm (Sticker n) :=
  (orbitEquiv hn).permCongrHom

@[simp, grind =]
theorem orbitPermEquiv_apply {n : ℕ} (hn : 2 ≤ n) (π : Equiv.Perm (OrbitSticker n))
    (s : Sticker n) :
    orbitPermEquiv hn π s = orbitToSticker hn (π (stickerToOrbit hn s)) := by
  rfl

@[simp, grind =]
theorem orbitPermEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Sticker n))
    (x : OrbitSticker n) :
    (orbitPermEquiv hn).symm σ x = stickerToOrbit hn (σ (orbitToSticker hn x)) := by
  rfl

end RubiksCube

end Papers.arxiv_2112_08602
