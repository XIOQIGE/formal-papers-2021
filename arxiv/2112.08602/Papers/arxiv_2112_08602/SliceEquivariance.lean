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

public import Papers.arxiv_2112_08602.OrbitEmbeddings

/-!
# Equivariance of Slice Moves and Whole-Cube Rotations on Cubie Orbits

This module defines the orbit-block factorizations `RubiksCube.sliceOrbitPerm` ($k < n / 2$) and
`RubiksCube.midSliceOrbitPerm` ($k = n / 2$ for odd $n$) on `OrbitSticker n`, proves their exact
equivariance with `sliceTurn n f k` under `orbitToSticker` and `orbitPermEquiv`, and establishes
that `CubeGroup n` is invariant under conjugation by whole-cube rotations `wholeRot n f` and
contains every central-slice commutator/coset `(wholeRot n f)⁻¹ * sliceTurn n f ⟨n / 2, _⟩`.

## Main declarations

- `RubiksCube.sliceOrbitPerm`, `RubiksCube.midSliceOrbitPerm`: orbit-block decomposition of
  non-central and central slice rotations on `OrbitSticker n`.
- `RubiksCube.sliceTurn_orbitToSticker`, `RubiksCube.sliceOrbitPerm_eq_conj`: equivariance and
  conjugation factorization for non-central slice turns `sliceTurn n f k` ($k < n / 2$).
- `RubiksCube.midSliceTurn_orbitToSticker`, `RubiksCube.midSliceOrbitPerm_eq_conj`: equivariance
  and conjugation factorization for central slice turns ($n$ odd).
- `RubiksCube.wholeRot_conj_mem_cubeGroup`, `RubiksCube.wholeRot_inv_conj_mem_cubeGroup`,
  `RubiksCube.halfSlicePair_mem_cubeGroup`,
  `RubiksCube.wholeRot_inv_mul_midSliceTurn_mem_cubeGroup`: whole-cube rotation invariance and
  central-slice reconciliation in `CubeGroup n`.

## Source correspondence

Corresponds to Section 2, Section 3.1,
and Section 3.2 of `arXiv:2112.08602` (v1, 2021-12-15).

## Formalization Notes

None in this equivariance layer.
-/

public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Orbit-Block Permutations for Non-Central and Central Slices -/

/-- Exact action of `sliceTurn n f ⟨k.1, _⟩` (`k : Fin (n / 2)`) on `OrbitSticker n`. -/
def sliceOrbitPerm (n : ℕ) (f : Face) (k : Fin (n / 2)) : Equiv.Perm (OrbitSticker n) :=
  if k.1 = 0 then
    ofCornerPerm n (cornerFaceTurn f) *
      ofSingleEdgePerm n (singleEdgeFaceTurn f) *
      blockCoupledEdgePerm n (fun _ ↦ coupledEdgeOuterTurn f) *
      blockCenterCornerPerm n (fun _ ↦ centerCornerOuterTurn f) *
      blockCenterEdgePerm n (fun _ ↦ centerEdgeOuterTurn f)
  else
    blockCoupledEdgePerm n (fun i ↦ if i.1.1 = k.1 then coupledEdgeSliceTurn f else 1) *
      blockCenterCornerPerm n (fun i ↦ if i.1.1 = k.1 then centerCornerSliceTurn f else 1) *
      blockCenterEdgePerm n (fun p ↦
        if p.1.1.1.1 = k.1 then centerEdgeFirstTurn f
        else if p.1.2.1.1 = k.1 then centerEdgeSecondTurn f
        else 1)

/-- Exact action of central-slice turn `sliceTurn n f ⟨n / 2, _⟩` (`Odd n`) on `OrbitSticker n`. -/
def midSliceOrbitPerm (n : ℕ) (f : Face) : Equiv.Perm (OrbitSticker n) :=
  ofSingleEdgePerm n (singleEdgeMidTurn f) *
    blockCenterEdgePerm n (fun p ↦ if p.1.2.1.1 = n / 2 then centerEdgeMidTurn f else 1) *
    ofFixedCenterPerm n ⟨rotFace f, rotFace f.opp,
      fun g ↦ rotFace_opp' f g, fun g ↦ rotFace_opp f g⟩

@[simp] theorem sliceOrbitPerm_zero_corner (n : ℕ) (f : Face) (k : Fin (n / 2)) (hk : k.1 = 0)
    (s : CornerSticker) :
    sliceOrbitPerm n f k (.corner s) = .corner (cornerFaceTurn f s) := by
  simp [sliceOrbitPerm, hk]

@[simp] theorem sliceOrbitPerm_zero_singleEdge (n : ℕ) (f : Face) (k : Fin (n / 2))
    (hk : k.1 = 0) (hodd : Odd n) (s : SingleEdgeSticker) :
    sliceOrbitPerm n f k (.singleEdge hodd s) = .singleEdge hodd (singleEdgeFaceTurn f s) := by
  simp [sliceOrbitPerm, hk]

@[simp] theorem sliceOrbitPerm_zero_coupledEdge (n : ℕ) (f : Face) (k : Fin (n / 2))
    (hk : k.1 = 0) (i : CoupledSliceIdx n) (s : CoupledEdgeSticker) :
    sliceOrbitPerm n f k (.coupledEdge i s) = .coupledEdge i (coupledEdgeOuterTurn f s) := by
  simp [sliceOrbitPerm, hk]

@[simp] theorem sliceOrbitPerm_zero_centerCorner (n : ℕ) (f : Face) (k : Fin (n / 2))
    (hk : k.1 = 0) (i : CoupledSliceIdx n) (p : CenterCornerPos) :
    sliceOrbitPerm n f k (.centerCorner i p) = .centerCorner i (centerCornerOuterTurn f p) := by
  simp [sliceOrbitPerm, hk]

@[simp] theorem sliceOrbitPerm_zero_centerEdge (n : ℕ) (f : Face) (k : Fin (n / 2))
    (hk : k.1 = 0) (p : CenterEdgeOrbitIdx n) (q : CenterEdgePos) :
    sliceOrbitPerm n f k (.centerEdge p q) = .centerEdge p (centerEdgeOuterTurn f q) := by
  simp [sliceOrbitPerm, hk]

@[simp] theorem sliceOrbitPerm_zero_fixedCenter (n : ℕ) (f : Face) (k : Fin (n / 2))
    (hk : k.1 = 0) (hodd : Odd n) (g : Face) :
    sliceOrbitPerm n f k (.fixedCenter hodd g) = .fixedCenter hodd g := by
  simp [sliceOrbitPerm, hk]

@[simp] theorem sliceOrbitPerm_pos_corner (n : ℕ) (f : Face) (k : Fin (n / 2)) (hk : k.1 ≠ 0)
    (s : CornerSticker) :
    sliceOrbitPerm n f k (.corner s) = .corner s := by
  simp [sliceOrbitPerm, hk]

@[simp] theorem sliceOrbitPerm_pos_singleEdge (n : ℕ) (f : Face) (k : Fin (n / 2))
    (hk : k.1 ≠ 0) (hodd : Odd n) (s : SingleEdgeSticker) :
    sliceOrbitPerm n f k (.singleEdge hodd s) = .singleEdge hodd s := by
  simp [sliceOrbitPerm, hk]

@[simp] theorem sliceOrbitPerm_pos_coupledEdge (n : ℕ) (f : Face) (k : Fin (n / 2))
    (hk : k.1 ≠ 0) (i : CoupledSliceIdx n) (s : CoupledEdgeSticker) :
    sliceOrbitPerm n f k (.coupledEdge i s) =
      if i.1.1 = k.1 then .coupledEdge i (coupledEdgeSliceTurn f s) else .coupledEdge i s := by
  simp only [sliceOrbitPerm, ite_eq_right hk, Equiv.Perm.mul_apply, blockCenterEdgePerm_coupledEdge,
    blockCenterCornerPerm_coupledEdge, blockCoupledEdgePerm_coupledEdge]
  split_ifs
  all_goals rfl

@[simp] theorem sliceOrbitPerm_pos_centerCorner (n : ℕ) (f : Face) (k : Fin (n / 2))
    (hk : k.1 ≠ 0) (i : CoupledSliceIdx n) (p : CenterCornerPos) :
    sliceOrbitPerm n f k (.centerCorner i p) =
      if i.1.1 = k.1 then .centerCorner i (centerCornerSliceTurn f p) else .centerCorner i p := by
  simp only [sliceOrbitPerm, ite_eq_right hk, Equiv.Perm.mul_apply,
    blockCenterEdgePerm_centerCorner, blockCenterCornerPerm_centerCorner,
    blockCoupledEdgePerm_centerCorner]
  split_ifs
  all_goals rfl

@[simp] theorem sliceOrbitPerm_pos_centerEdge (n : ℕ) (f : Face) (k : Fin (n / 2))
    (hk : k.1 ≠ 0) (p : CenterEdgeOrbitIdx n) (q : CenterEdgePos) :
    sliceOrbitPerm n f k (.centerEdge p q) =
      if p.1.1.1.1 = k.1 then .centerEdge p (centerEdgeFirstTurn f q)
      else if p.1.2.1.1 = k.1 then .centerEdge p (centerEdgeSecondTurn f q)
      else .centerEdge p q := by
  simp only [sliceOrbitPerm, ite_eq_right hk, Equiv.Perm.mul_apply, blockCenterEdgePerm_centerEdge,
    blockCenterCornerPerm_centerEdge, blockCoupledEdgePerm_centerEdge]
  split_ifs
  all_goals rfl

@[simp] theorem sliceOrbitPerm_pos_fixedCenter (n : ℕ) (f : Face) (k : Fin (n / 2))
    (hk : k.1 ≠ 0) (hodd : Odd n) (g : Face) :
    sliceOrbitPerm n f k (.fixedCenter hodd g) = .fixedCenter hodd g := by
  simp [sliceOrbitPerm, hk]

@[simp] theorem midSliceOrbitPerm_corner (n : ℕ) (f : Face) (s : CornerSticker) :
    midSliceOrbitPerm n f (.corner s) = .corner s := by
  simp [midSliceOrbitPerm]

@[simp] theorem midSliceOrbitPerm_singleEdge (n : ℕ) (f : Face) (hodd : Odd n)
    (s : SingleEdgeSticker) :
    midSliceOrbitPerm n f (.singleEdge hodd s) = .singleEdge hodd (singleEdgeMidTurn f s) := by
  simp [midSliceOrbitPerm]

@[simp] theorem midSliceOrbitPerm_coupledEdge (n : ℕ) (f : Face) (i : CoupledSliceIdx n)
    (s : CoupledEdgeSticker) :
    midSliceOrbitPerm n f (.coupledEdge i s) = .coupledEdge i s := by
  simp [midSliceOrbitPerm]

@[simp] theorem midSliceOrbitPerm_centerCorner (n : ℕ) (f : Face) (i : CoupledSliceIdx n)
    (p : CenterCornerPos) :
    midSliceOrbitPerm n f (.centerCorner i p) = .centerCorner i p := by
  simp [midSliceOrbitPerm]

@[simp] theorem midSliceOrbitPerm_centerEdge (n : ℕ) (f : Face) (p : CenterEdgeOrbitIdx n)
    (q : CenterEdgePos) :
    midSliceOrbitPerm n f (.centerEdge p q) =
      if p.1.2.1.1 = n / 2 then .centerEdge p (centerEdgeMidTurn f q) else .centerEdge p q := by
  simp only [midSliceOrbitPerm, Equiv.Perm.mul_apply, ofFixedCenterPerm_centerEdge,
    blockCenterEdgePerm_centerEdge, ofSingleEdgePerm_centerEdge]
  split_ifs
  all_goals rfl

@[simp] theorem midSliceOrbitPerm_fixedCenter (n : ℕ) (f : Face) (hodd : Odd n) (g : Face) :
    midSliceOrbitPerm n f (.fixedCenter hodd g) = .fixedCenter hodd (rotFace f g) := by
  simp [midSliceOrbitPerm]

/-! ### Finite Template Equivariance Lemmas -/

private lemma corner_turn_equiv (f : Face) (s : CornerSticker) :
    (s.1.vec f.axis = f.sign →
      (∀ a : Axis, rotVec f s.1.vec a = (cornerFaceTurn f s).1.vec a) ∧
      rotFace f (cornerStickerFace s) = cornerStickerFace (cornerFaceTurn f s)) ∧
    (s.1.vec f.axis ≠ f.sign → cornerFaceTurn f s = s) := by
  rcases s with ⟨⟨bx, by_, bz⟩, o⟩
  cases f
  all_goals cases bx
  all_goals cases by_
  all_goals cases bz
  all_goals fin_cases o
  all_goals exact ⟨fun h ↦ by
      first
      | exact absurd h (by decide)
      | exact ⟨fun a ↦ by
          cases a
          all_goals decide, by decide⟩,
    fun h ↦ by first | exact absurd h (by decide) | decide⟩

private lemma singleEdge_face_equiv (f : Face) (s : SingleEdgeSticker) :
    (s.1.vec f.axis = f.sign →
      (∀ a : Axis, rotVec f s.1.vec a = (singleEdgeFaceTurn f s).1.vec a) ∧
      rotFace f (singleEdgeStickerFace s) = singleEdgeStickerFace (singleEdgeFaceTurn f s)) ∧
    (s.1.vec f.axis ≠ f.sign → singleEdgeFaceTurn f s = s) := by
  rcases s with ⟨⟨a₀, b₁, b₂⟩, o⟩
  cases f
  all_goals cases a₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals exact ⟨fun h ↦ by
      first
      | exact absurd h (by decide)
      | exact ⟨fun a ↦ by
          cases a
          all_goals decide, by decide⟩,
    fun h ↦ by first | exact absurd h (by decide) | decide⟩

private lemma singleEdge_mid_equiv (f : Face) (s : SingleEdgeSticker) :
    (s.1.vec f.axis = 0 →
      (∀ a : Axis, rotVec f s.1.vec a = (singleEdgeMidTurn f s).1.vec a) ∧
      rotFace f (singleEdgeStickerFace s) = singleEdgeStickerFace (singleEdgeMidTurn f s)) ∧
    (s.1.vec f.axis ≠ 0 → singleEdgeMidTurn f s = s) := by
  rcases s with ⟨⟨a₀, b₁, b₂⟩, o⟩
  cases f
  all_goals cases a₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals exact ⟨fun h ↦ by
      first
      | exact absurd h (by decide)
      | exact ⟨fun a ↦ by
          cases a
          all_goals decide, by decide⟩,
    fun h ↦ by first | exact absurd h (by decide) | decide⟩

private lemma coupledEdge_outer_equiv (f : Face) (s : CoupledEdgeSticker) :
    (s.1.outerVec f.axis = f.sign →
      (∀ a : Axis, rotVec f s.1.outerVec a = (coupledEdgeOuterTurn f s).1.outerVec a) ∧
      (∀ a : Axis, rotVec f s.1.innerVec a = (coupledEdgeOuterTurn f s).1.innerVec a) ∧
      rotFace f (coupledEdgeStickerFace s) = coupledEdgeStickerFace (coupledEdgeOuterTurn f s)) ∧
    (s.1.outerVec f.axis ≠ f.sign → coupledEdgeOuterTurn f s = s) := by
  rcases s with ⟨⟨a₀, b₀, b₁, b₂⟩, o⟩
  cases f
  all_goals cases a₀
  all_goals cases b₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals exact ⟨fun h ↦ by
      first
      | exact absurd h (by decide)
      | exact ⟨fun a ↦ by
          cases a
          all_goals decide, fun a ↦ by
          cases a
          all_goals decide, by decide⟩,
    fun h ↦ by first | exact absurd h (by decide) | decide⟩

private lemma coupledEdge_slice_equiv (f : Face) (s : CoupledEdgeSticker) :
    (s.1.innerVec f.axis = f.sign →
      (∀ a : Axis, rotVec f s.1.outerVec a = (coupledEdgeSliceTurn f s).1.outerVec a) ∧
      (∀ a : Axis, rotVec f s.1.innerVec a = (coupledEdgeSliceTurn f s).1.innerVec a) ∧
      rotFace f (coupledEdgeStickerFace s) = coupledEdgeStickerFace (coupledEdgeSliceTurn f s)) ∧
    (s.1.innerVec f.axis ≠ f.sign → coupledEdgeSliceTurn f s = s) := by
  rcases s with ⟨⟨a₀, b₀, b₁, b₂⟩, o⟩
  cases f
  all_goals cases a₀
  all_goals cases b₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals exact ⟨fun h ↦ by
      first
      | exact absurd h (by decide)
      | exact ⟨fun a ↦ by
          cases a
          all_goals decide, fun a ↦ by
          cases a
          all_goals decide, by decide⟩,
    fun h ↦ by first | exact absurd h (by decide) | decide⟩

private lemma centerCorner_outer_equiv (f : Face) (p : CenterCornerPos) :
    (p.outerVec f.axis = f.sign →
      (∀ a : Axis, rotVec f p.outerVec a = (centerCornerOuterTurn f p).outerVec a) ∧
      (∀ a : Axis, rotVec f p.innerVec a = (centerCornerOuterTurn f p).innerVec a) ∧
      rotFace f p.1 = (centerCornerOuterTurn f p).1) ∧
    (p.outerVec f.axis ≠ f.sign → centerCornerOuterTurn f p = p) := by
  rcases p with ⟨g, q⟩
  cases f
  all_goals cases g
  all_goals fin_cases q
  all_goals exact ⟨fun h ↦ by
      first
      | exact absurd h (by decide)
      | exact ⟨fun a ↦ by
          cases a
          all_goals decide, fun a ↦ by
          cases a
          all_goals decide, by decide⟩,
    fun h ↦ by first | exact absurd h (by decide) | decide⟩

private lemma centerCorner_slice_equiv (f : Face) (p : CenterCornerPos) :
    (p.outerVec f.axis = 0 ∧ p.innerVec f.axis = f.sign →
      (∀ a : Axis, rotVec f p.outerVec a = (centerCornerSliceTurn f p).outerVec a) ∧
      (∀ a : Axis, rotVec f p.innerVec a = (centerCornerSliceTurn f p).innerVec a) ∧
      rotFace f p.1 = (centerCornerSliceTurn f p).1) ∧
    (¬(p.outerVec f.axis = 0 ∧ p.innerVec f.axis = f.sign) → centerCornerSliceTurn f p = p) := by
  rcases p with ⟨g, q⟩
  cases f
  all_goals cases g
  all_goals fin_cases q
  all_goals exact ⟨fun h ↦ by
      first
      | exact absurd h (by decide)
      | exact ⟨fun a ↦ by
          cases a
          all_goals decide, fun a ↦ by
          cases a
          all_goals decide, by decide⟩,
    fun h ↦ by first | exact absurd h (by decide) | decide⟩

private def centerEdgeTurnOfMode : Fin 4 → Face → Equiv.Perm CenterEdgePos
  | 0 => centerEdgeOuterTurn
  | 1 => centerEdgeFirstTurn
  | 2 => centerEdgeSecondTurn
  | 3 => centerEdgeMidTurn

private def centerEdgeCondBool : Fin 4 → Face → CenterEdgePos → Bool
  | 0, f, q => decide (q.outerVec f.axis = f.sign)
  | 1, f, q => decide (q.firstVec f.axis = f.sign)
  | 2, f, q => decide (q.secondVec f.axis = f.sign)
  | 3, f, q => decide (q.outerVec f.axis = 0 ∧ q.firstVec f.axis = 0)

private lemma centerEdge_equiv_of_mode (m : Fin 4) (f : Face) (q : CenterEdgePos) :
    (centerEdgeCondBool m f q = true →
      (∀ a : Axis, rotVec f q.outerVec a = (centerEdgeTurnOfMode m f q).outerVec a) ∧
      (∀ a : Axis, rotVec f q.firstVec a = (centerEdgeTurnOfMode m f q).firstVec a) ∧
      (∀ a : Axis, rotVec f q.secondVec a = (centerEdgeTurnOfMode m f q).secondVec a) ∧
      rotFace f q.1 = (centerEdgeTurnOfMode m f q).1) ∧
    (centerEdgeCondBool m f q = false → centerEdgeTurnOfMode m f q = q) := by
  rcases q with ⟨g, r⟩
  fin_cases m
  all_goals cases f
  all_goals cases g
  all_goals fin_cases r
  all_goals exact ⟨fun h ↦ by
      first
      | exact absurd h (by decide)
      | exact ⟨fun a ↦ by
          cases a
          all_goals decide, fun a ↦ by
          cases a
          all_goals decide, fun a ↦ by
          cases a
          all_goals decide, by decide⟩,
    fun h ↦ by first | exact absurd h (by decide) | decide⟩

private lemma centerEdge_outer_equiv (f : Face) (q : CenterEdgePos) :
    (q.outerVec f.axis = f.sign →
      (∀ a : Axis, rotVec f q.outerVec a = (centerEdgeOuterTurn f q).outerVec a) ∧
      (∀ a : Axis, rotVec f q.firstVec a = (centerEdgeOuterTurn f q).firstVec a) ∧
      (∀ a : Axis, rotVec f q.secondVec a = (centerEdgeOuterTurn f q).secondVec a) ∧
      rotFace f q.1 = (centerEdgeOuterTurn f q).1) ∧
    (q.outerVec f.axis ≠ f.sign → centerEdgeOuterTurn f q = q) := by
  have h := centerEdge_equiv_of_mode 0 f q
  exact ⟨fun hc ↦ h.1 (by simp [centerEdgeCondBool, hc]),
    fun hc ↦ h.2 (by simp [centerEdgeCondBool, hc])⟩

private lemma centerEdge_first_equiv (f : Face) (q : CenterEdgePos) :
    (q.firstVec f.axis = f.sign →
      (∀ a : Axis, rotVec f q.outerVec a = (centerEdgeFirstTurn f q).outerVec a) ∧
      (∀ a : Axis, rotVec f q.firstVec a = (centerEdgeFirstTurn f q).firstVec a) ∧
      (∀ a : Axis, rotVec f q.secondVec a = (centerEdgeFirstTurn f q).secondVec a) ∧
      rotFace f q.1 = (centerEdgeFirstTurn f q).1) ∧
    (q.firstVec f.axis ≠ f.sign → centerEdgeFirstTurn f q = q) := by
  have h := centerEdge_equiv_of_mode 1 f q
  exact ⟨fun hc ↦ h.1 (by simp [centerEdgeCondBool, hc]),
    fun hc ↦ h.2 (by simp [centerEdgeCondBool, hc])⟩

private lemma centerEdge_second_equiv (f : Face) (q : CenterEdgePos) :
    (q.secondVec f.axis = f.sign →
      (∀ a : Axis, rotVec f q.outerVec a = (centerEdgeSecondTurn f q).outerVec a) ∧
      (∀ a : Axis, rotVec f q.firstVec a = (centerEdgeSecondTurn f q).firstVec a) ∧
      (∀ a : Axis, rotVec f q.secondVec a = (centerEdgeSecondTurn f q).secondVec a) ∧
      rotFace f q.1 = (centerEdgeSecondTurn f q).1) ∧
    (q.secondVec f.axis ≠ f.sign → centerEdgeSecondTurn f q = q) := by
  have h := centerEdge_equiv_of_mode 2 f q
  exact ⟨fun hc ↦ h.1 (by simp [centerEdgeCondBool, hc]),
    fun hc ↦ h.2 (by simp [centerEdgeCondBool, hc])⟩

private lemma centerEdge_mid_equiv (f : Face) (q : CenterEdgePos) :
    (q.outerVec f.axis = 0 ∧ q.firstVec f.axis = 0 →
      (∀ a : Axis, rotVec f q.outerVec a = (centerEdgeMidTurn f q).outerVec a) ∧
      (∀ a : Axis, rotVec f q.firstVec a = (centerEdgeMidTurn f q).firstVec a) ∧
      (∀ a : Axis, rotVec f q.secondVec a = (centerEdgeMidTurn f q).secondVec a) ∧
      rotFace f q.1 = (centerEdgeMidTurn f q).1) ∧
    (¬(q.outerVec f.axis = 0 ∧ q.firstVec f.axis = 0) → centerEdgeMidTurn f q = q) := by
  have h := centerEdge_equiv_of_mode 3 f q
  exact ⟨fun hc ↦ h.1 (by simp [centerEdgeCondBool, hc]),
    fun hc ↦ h.2 (by simp [centerEdgeCondBool, hc])⟩

/-! ### Equivariance Theorems for `sliceTurn` and `midSliceTurn` -/

/-- Equivariance of `sliceTurn` (`k < n / 2`) with `sliceOrbitPerm` on `OrbitSticker n`. -/
theorem sliceTurn_orbitToSticker {n : ℕ} (hn : 2 ≤ n) (f : Face) (k : Fin (n / 2))
    (x : OrbitSticker n) :
    sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ (orbitToSticker hn x) =
      orbitToSticker hn (sliceOrbitPerm n f k x) := by
  let R : ℤ := (n : ℤ) - 1
  have hR : 0 < R := by dsimp only [R]; omega
  have hfs := f.sign_eq_one_or_neg_one
  by_cases hk0 : k.1 = 0
  · have hsc : sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ = f.sign * R := by
      rw [sliceCoord_def, hk0]; simp [R]
    cases x with
    | corner s =>
      rw [sliceOrbitPerm_zero_corner n f k hk0]
      have heq := corner_turn_equiv f s
      by_cases hm : (orbitToSticker hn (.corner s)).pos f.axis =
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
      · have hs_eq : s.1.vec f.axis = f.sign := by
          rw [orbitToSticker_corner_pos, hsc, mul_comm f.sign R] at hm
          exact mul_left_cancel₀ hR.ne' hm
        obtain ⟨hv, hnorm⟩ := heq.1 hs_eq
        refine Sticker.ext (funext fun a ↦ ?_) ?_
        · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_corner_pos, orbitToSticker_corner_pos,
            rotVec_smul]
          exact congrArg (R * ·) (hv a)
        · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_corner_norm,
            orbitToSticker_corner_norm]
          exact hnorm
      · have hs_ne : s.1.vec f.axis ≠ f.sign := fun h ↦ hm (by
          rw [orbitToSticker_corner_pos, hsc]; dsimp only; rw [h, mul_comm])
        rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
    | singleEdge hodd s =>
      rw [sliceOrbitPerm_zero_singleEdge n f k hk0]
      have heq := singleEdge_face_equiv f s
      by_cases hm : (orbitToSticker hn (.singleEdge hodd s)).pos f.axis =
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
      · have hs_eq : s.1.vec f.axis = f.sign := by
          rw [orbitToSticker_singleEdge_pos, hsc, mul_comm f.sign R] at hm
          exact mul_left_cancel₀ hR.ne' hm
        obtain ⟨hv, hnorm⟩ := heq.1 hs_eq
        refine Sticker.ext (funext fun a ↦ ?_) ?_
        · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_singleEdge_pos,
            orbitToSticker_singleEdge_pos, rotVec_smul]
          exact congrArg (R * ·) (hv a)
        · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_singleEdge_norm,
            orbitToSticker_singleEdge_norm]
          exact hnorm
      · have hs_ne : s.1.vec f.axis ≠ f.sign := fun h ↦ hm (by
          rw [orbitToSticker_singleEdge_pos, hsc]; dsimp only; rw [h, mul_comm])
        rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
    | coupledEdge i s =>
      rw [sliceOrbitPerm_zero_coupledEdge n f k hk0]
      have hd_pos : 0 < orbitDist n i.1.1 := orbitDist_coupledSlice_pos i
      have hd_lt : orbitDist n i.1.1 < R := orbitDist_coupledSlice_lt i
      have heq := coupledEdge_outer_equiv f s
      have hvals := coupledEdge_vec_vals s.1 f.axis
      by_cases hm : (orbitToSticker hn (.coupledEdge i s)).pos f.axis =
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
      · have hs_eq : s.1.outerVec f.axis = f.sign := by
          rw [orbitToSticker_coupledEdge_pos, hsc] at hm
          dsimp only at hm
          rcases hvals with ⟨ho, hi⟩ | ⟨ho, hi⟩
          · rw [ho, mul_zero, zero_add] at hm
            exfalso
            rcases hfs with h1 | h1
            all_goals rcases hi with h2 | h2
            all_goals rw [h1, h2] at hm
            all_goals omega
          · rw [hi, mul_zero, add_zero, mul_comm f.sign R] at hm
            exact mul_left_cancel₀ hR.ne' hm
        obtain ⟨ho, hi, hnorm⟩ := heq.1 hs_eq
        refine Sticker.ext (funext fun a ↦ ?_) ?_
        · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_coupledEdge_pos,
            orbitToSticker_coupledEdge_pos, rotVec_add, rotVec_smul, rotVec_smul]
          dsimp only; rw [ho a, hi a]
        · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_coupledEdge_norm,
            orbitToSticker_coupledEdge_norm]
          exact hnorm
      · have hs_ne : s.1.outerVec f.axis ≠ f.sign := fun h ↦ hm (by
          rcases hvals with ⟨ho, _⟩ | ⟨_, hi⟩
          · exact (f.sign_ne_zero (ho ▸ h).symm).elim
          · rw [orbitToSticker_coupledEdge_pos, hsc]; dsimp only
            rw [h, hi, mul_zero, add_zero, mul_comm])
        rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
    | centerCorner i p =>
      rw [sliceOrbitPerm_zero_centerCorner n f k hk0]
      have hd_pos : 0 < orbitDist n i.1.1 := orbitDist_coupledSlice_pos i
      have hd_lt : orbitDist n i.1.1 < R := orbitDist_coupledSlice_lt i
      have heq := centerCorner_outer_equiv f p
      have hvals := centerCorner_vec_vals p f.axis
      by_cases hm : (orbitToSticker hn (.centerCorner i p)).pos f.axis =
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
      · have hs_eq : p.outerVec f.axis = f.sign := by
          rw [orbitToSticker_centerCorner_pos, hsc] at hm
          dsimp only at hm
          rcases hvals with ⟨ho, hi⟩ | ⟨ho, hi⟩
          · rw [ho, mul_zero, zero_add] at hm
            exfalso
            rcases hfs with h1 | h1
            all_goals rcases hi with h2 | h2
            all_goals rw [h1, h2] at hm
            all_goals omega
          · rw [hi, mul_zero, add_zero, mul_comm f.sign R] at hm
            exact mul_left_cancel₀ hR.ne' hm
        obtain ⟨ho, hi, hnorm⟩ := heq.1 hs_eq
        refine Sticker.ext (funext fun a ↦ ?_) ?_
        · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_centerCorner_pos,
            orbitToSticker_centerCorner_pos, rotVec_add, rotVec_smul, rotVec_smul]
          dsimp only; rw [ho a, hi a]
        · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_centerCorner_norm,
            orbitToSticker_centerCorner_norm]
          exact hnorm
      · have hs_ne : p.outerVec f.axis ≠ f.sign := fun h ↦ hm (by
          rcases hvals with ⟨ho, _⟩ | ⟨_, hi⟩
          · exact (f.sign_ne_zero (ho ▸ h).symm).elim
          · rw [orbitToSticker_centerCorner_pos, hsc]; dsimp only
            rw [h, hi, mul_zero, add_zero, mul_comm])
        rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
    | centerEdge p q =>
      rw [sliceOrbitPerm_zero_centerEdge n f k hk0]
      have hi_pos : 0 < orbitDist n p.1.1.1.1 := orbitDist_coupledSlice_pos p.1.1
      have hi_lt : orbitDist n p.1.1.1.1 < R := orbitDist_coupledSlice_lt p.1.1
      have hj_nn : 0 ≤ orbitDist n p.1.2.1.1 := orbitDist_centerSlice_nonneg p.1.2
      have hj_lt : orbitDist n p.1.2.1.1 < R := orbitDist_centerSlice_lt p.1.2
      have heq := centerEdge_outer_equiv f q
      have hvals := centerEdge_vec_vals q f.axis
      by_cases hm : (orbitToSticker hn (.centerEdge p q)).pos f.axis =
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
      · have hs_eq : q.outerVec f.axis = f.sign := by
          rw [orbitToSticker_centerEdge_pos, hsc] at hm
          dsimp only at hm
          rcases hvals with ⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩
          · rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero, mul_comm f.sign R] at hm
            exact mul_left_cancel₀ hR.ne' hm
          · rw [ho, h2, mul_zero, mul_zero, zero_add, add_zero] at hm
            exfalso
            rcases hfs with hf1 | hf1
            all_goals rcases h1 with h1' | h1'
            all_goals rw [hf1, h1'] at hm
            all_goals omega
          · rw [ho, h1, mul_zero, mul_zero, zero_add, zero_add] at hm
            exfalso
            rcases hfs with hf1 | hf1
            all_goals rcases h2 with h2' | h2'
            all_goals rw [hf1, h2'] at hm
            all_goals omega
        obtain ⟨ho, h1, h2, hnorm⟩ := heq.1 hs_eq
        refine Sticker.ext (funext fun a ↦ ?_) ?_
        · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_centerEdge_pos,
            orbitToSticker_centerEdge_pos, rotVec_add, rotVec_add, rotVec_smul, rotVec_smul,
            rotVec_smul]
          dsimp only; rw [ho a, h1 a, h2 a]
        · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_centerEdge_norm,
            orbitToSticker_centerEdge_norm]
          exact hnorm
      · have hs_ne : q.outerVec f.axis ≠ f.sign := fun h ↦ hm (by
          rcases hvals with ⟨_, h1, h2⟩ | ⟨ho, _, _⟩ | ⟨ho, _, _⟩
          · rw [orbitToSticker_centerEdge_pos, hsc]; dsimp only
            rw [h, h1, h2, mul_zero, mul_zero, add_zero, add_zero, mul_comm]
          · exact (f.sign_ne_zero (ho ▸ h).symm).elim
          · exact (f.sign_ne_zero (ho ▸ h).symm).elim)
        rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
    | fixedCenter hodd g =>
      rw [sliceOrbitPerm_zero_fixedCenter n f k hk0]
      by_cases hm : (orbitToSticker hn (.fixedCenter hodd g)).pos f.axis =
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
      · have hg : g = f := by
          rw [orbitToSticker_fixedCenter_pos, hsc, mul_comm f.sign R] at hm
          have hgn : g.normalVec f.axis = f.sign := mul_left_cancel₀ hR.ne' hm
          revert hgn
          cases f
          all_goals cases g
          all_goals decide
        subst g
        refine Sticker.ext (funext fun a ↦ ?_) ?_
        · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_fixedCenter_pos, rotVec_smul,
            rotVec_normalVec, rotFace_self]
        · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_fixedCenter_norm]
          exact rotFace_self f
      · rw [sliceTurn_apply_of_not_mem hm]
  · have hk_pos : 0 < orbitDist n k.1 := by
      have hk2 := k.2; rw [orbitDist_def]; omega
    have hk_lt : orbitDist n k.1 < R := by
      have hk2 := k.2; rw [orbitDist_def]; dsimp only [R]; omega
    have hsc : sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ =
        f.sign * orbitDist n k.1 := by
      rw [sliceCoord_def, orbitDist_def]
    cases x with
    | corner s =>
      rw [sliceOrbitPerm_pos_corner n f k hk0]
      have hm : (orbitToSticker hn (.corner s)).pos f.axis ≠
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by
        rw [orbitToSticker_corner_pos, hsc]; dsimp only
        rcases cornerPos_vec_cases s.1 f.axis with hv1 | hv1
        all_goals rcases hfs with hf1 | hf1
        all_goals rw [hv1, hf1]
        all_goals omega
      exact sliceTurn_apply_of_not_mem hm
    | singleEdge hodd s =>
      rw [sliceOrbitPerm_pos_singleEdge n f k hk0]
      have hm : (orbitToSticker hn (.singleEdge hodd s)).pos f.axis ≠
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by
        rw [orbitToSticker_singleEdge_pos, hsc]; dsimp only
        rcases singleEdgePos_vec_cases s.1 f.axis with hv1 | hv1 | hv1
        all_goals rcases hfs with hf1 | hf1
        all_goals rw [hv1, hf1]
        all_goals omega
      exact sliceTurn_apply_of_not_mem hm
    | coupledEdge i s =>
      rw [sliceOrbitPerm_pos_coupledEdge n f k hk0]
      have hd_pos : 0 < orbitDist n i.1.1 := orbitDist_coupledSlice_pos i
      have hd_lt : orbitDist n i.1.1 < R := orbitDist_coupledSlice_lt i
      have hvals := coupledEdge_vec_vals s.1 f.axis
      by_cases hik : i.1.1 = k.1
      · rw [ite_eq_left hik]
        have heq := coupledEdge_slice_equiv f s
        by_cases hm : (orbitToSticker hn (.coupledEdge i s)).pos f.axis =
            sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
        · have hs_eq : s.1.innerVec f.axis = f.sign := by
            rw [orbitToSticker_coupledEdge_pos, hsc, hik] at hm
            dsimp only at hm
            rcases hvals with ⟨ho, hi⟩ | ⟨ho, hi⟩
            · rw [ho, mul_zero, zero_add, mul_comm f.sign (orbitDist n k.1)] at hm
              exact mul_left_cancel₀ hk_pos.ne' hm
            · rw [hi, mul_zero, add_zero] at hm
              exfalso
              rcases ho with h1 | h1
              all_goals rcases hfs with hf1 | hf1
              all_goals rw [h1, hf1] at hm
              all_goals omega
          obtain ⟨ho, hi, hnorm⟩ := heq.1 hs_eq
          refine Sticker.ext (funext fun a ↦ ?_) ?_
          · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_coupledEdge_pos,
              orbitToSticker_coupledEdge_pos, rotVec_add, rotVec_smul, rotVec_smul]
            dsimp only; rw [ho a, hi a]
          · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_coupledEdge_norm,
              orbitToSticker_coupledEdge_norm]
            exact hnorm
        · have hs_ne : s.1.innerVec f.axis ≠ f.sign := fun h ↦ hm (by
            rcases hvals with ⟨ho, _⟩ | ⟨_, hi⟩
            · rw [orbitToSticker_coupledEdge_pos, hsc, hik]; dsimp only
              rw [ho, h, mul_zero, zero_add, mul_comm]
            · exact (f.sign_ne_zero (hi ▸ h).symm).elim)
          rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
      · rw [ite_eq_right hik]
        have hne : orbitDist n i.1.1 ≠ orbitDist n k.1 := fun h ↦ hik (orbitDist_inj h)
        have hm : (orbitToSticker hn (.coupledEdge i s)).pos f.axis ≠
            sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by
          rw [orbitToSticker_coupledEdge_pos, hsc]; dsimp only
          rcases hvals with ⟨ho, hi⟩ | ⟨ho, hi⟩
          · rw [ho, mul_zero, zero_add]
            rcases hi with h1 | h1
            all_goals rcases hfs with hf1 | hf1
            all_goals rw [h1, hf1]
            all_goals omega
          · rw [hi, mul_zero, add_zero]
            rcases ho with h1 | h1
            all_goals rcases hfs with hf1 | hf1
            all_goals rw [h1, hf1]
            all_goals omega
        exact sliceTurn_apply_of_not_mem hm
    | centerCorner i p =>
      rw [sliceOrbitPerm_pos_centerCorner n f k hk0]
      have hd_pos : 0 < orbitDist n i.1.1 := orbitDist_coupledSlice_pos i
      have hd_lt : orbitDist n i.1.1 < R := orbitDist_coupledSlice_lt i
      have hvals := centerCorner_vec_vals p f.axis
      by_cases hik : i.1.1 = k.1
      · rw [ite_eq_left hik]
        have heq := centerCorner_slice_equiv f p
        by_cases hm : (orbitToSticker hn (.centerCorner i p)).pos f.axis =
            sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
        · have hs_eq : p.outerVec f.axis = 0 ∧ p.innerVec f.axis = f.sign := by
            rw [orbitToSticker_centerCorner_pos, hsc, hik] at hm
            dsimp only at hm
            rcases hvals with ⟨ho, hi⟩ | ⟨ho, hi⟩
            · rw [ho, mul_zero, zero_add, mul_comm f.sign (orbitDist n k.1)] at hm
              exact ⟨ho, mul_left_cancel₀ hk_pos.ne' hm⟩
            · rw [hi, mul_zero, add_zero] at hm
              exfalso
              rcases ho with h1 | h1
              all_goals rcases hfs with hf1 | hf1
              all_goals rw [h1, hf1] at hm
              all_goals omega
          obtain ⟨ho, hi, hnorm⟩ := heq.1 hs_eq
          refine Sticker.ext (funext fun a ↦ ?_) ?_
          · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_centerCorner_pos,
              orbitToSticker_centerCorner_pos, rotVec_add, rotVec_smul, rotVec_smul]
            dsimp only; rw [ho a, hi a]
          · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_centerCorner_norm,
              orbitToSticker_centerCorner_norm]
            exact hnorm
        · have hs_ne : ¬(p.outerVec f.axis = 0 ∧ p.innerVec f.axis = f.sign) := fun h ↦ hm (by
            rw [orbitToSticker_centerCorner_pos, hsc, hik]; dsimp only
            rw [h.1, h.2, mul_zero, zero_add, mul_comm])
          rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
      · rw [ite_eq_right hik]
        have hne : orbitDist n i.1.1 ≠ orbitDist n k.1 := fun h ↦ hik (orbitDist_inj h)
        have hm : (orbitToSticker hn (.centerCorner i p)).pos f.axis ≠
            sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by
          rw [orbitToSticker_centerCorner_pos, hsc]; dsimp only
          rcases hvals with ⟨ho, hi⟩ | ⟨ho, hi⟩
          · rw [ho, mul_zero, zero_add]
            rcases hi with h1 | h1
            all_goals rcases hfs with hf1 | hf1
            all_goals rw [h1, hf1]
            all_goals omega
          · rw [hi, mul_zero, add_zero]
            rcases ho with h1 | h1
            all_goals rcases hfs with hf1 | hf1
            all_goals rw [h1, hf1]
            all_goals omega
        exact sliceTurn_apply_of_not_mem hm
    | centerEdge p q =>
      rw [sliceOrbitPerm_pos_centerEdge n f k hk0]
      have hi_pos : 0 < orbitDist n p.1.1.1.1 := orbitDist_coupledSlice_pos p.1.1
      have hi_lt : orbitDist n p.1.1.1.1 < R := orbitDist_coupledSlice_lt p.1.1
      have hj_nn : 0 ≤ orbitDist n p.1.2.1.1 := orbitDist_centerSlice_nonneg p.1.2
      have hj_lt : orbitDist n p.1.2.1.1 < R := orbitDist_centerSlice_lt p.1.2
      have hij : orbitDist n p.1.1.1.1 ≠ orbitDist n p.1.2.1.1 := orbitDist_centerEdge_ne p
      have hvals := centerEdge_vec_vals q f.axis
      by_cases hik : p.1.1.1.1 = k.1
      · rw [ite_eq_left hik]
        have heq := centerEdge_first_equiv f q
        by_cases hm : (orbitToSticker hn (.centerEdge p q)).pos f.axis =
            sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
        · have hs_eq : q.firstVec f.axis = f.sign := by
            rw [orbitToSticker_centerEdge_pos, hsc, hik] at hm
            dsimp only at hm
            rcases hvals with ⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩
            · rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at hm
              exfalso
              rcases ho with ha | ha
              all_goals rcases hfs with hf1 | hf1
              all_goals rw [ha, hf1] at hm
              all_goals omega
            · rw [ho, h2, mul_zero, mul_zero, zero_add, add_zero,
                mul_comm f.sign (orbitDist n k.1)] at hm
              exact mul_left_cancel₀ hk_pos.ne' hm
            · rw [ho, h1, mul_zero, mul_zero, zero_add, zero_add] at hm
              exfalso
              rcases h2 with ha | ha
              all_goals rcases hfs with hf1 | hf1
              all_goals rw [ha, hf1] at hm
              all_goals rw [hik] at hij
              all_goals omega
          obtain ⟨ho, h1, h2, hnorm⟩ := heq.1 hs_eq
          refine Sticker.ext (funext fun a ↦ ?_) ?_
          · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_centerEdge_pos,
              orbitToSticker_centerEdge_pos, rotVec_add, rotVec_add, rotVec_smul, rotVec_smul,
              rotVec_smul]
            dsimp only; rw [ho a, h1 a, h2 a]
          · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_centerEdge_norm,
              orbitToSticker_centerEdge_norm]
            exact hnorm
        · have hs_ne : q.firstVec f.axis ≠ f.sign := fun h ↦ hm (by
            rcases hvals with ⟨_, h1, _⟩ | ⟨ho, _, h2⟩ | ⟨_, h1, _⟩
            · exact (f.sign_ne_zero (h1 ▸ h).symm).elim
            · rw [orbitToSticker_centerEdge_pos, hsc, hik]; dsimp only
              rw [ho, h, h2, mul_zero, mul_zero, zero_add, add_zero, mul_comm]
            · exact (f.sign_ne_zero (h1 ▸ h).symm).elim)
          rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
      · by_cases hjk : p.1.2.1.1 = k.1
        · rw [ite_eq_right hik, ite_eq_left hjk]
          have heq := centerEdge_second_equiv f q
          by_cases hm : (orbitToSticker hn (.centerEdge p q)).pos f.axis =
              sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩
          · have hs_eq : q.secondVec f.axis = f.sign := by
              rw [orbitToSticker_centerEdge_pos, hsc, hjk] at hm
              dsimp only at hm
              rcases hvals with ⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩
              · rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at hm
                exfalso
                rcases ho with ha | ha
                all_goals rcases hfs with hf1 | hf1
                all_goals rw [ha, hf1] at hm
                all_goals omega
              · rw [ho, h2, mul_zero, mul_zero, zero_add, add_zero] at hm
                exfalso
                rcases h1 with ha | ha
                all_goals rcases hfs with hf1 | hf1
                all_goals rw [ha, hf1] at hm
                all_goals rw [hjk] at hij
                all_goals omega
              · rw [ho, h1, mul_zero, mul_zero, zero_add, zero_add,
                  mul_comm f.sign (orbitDist n k.1)] at hm
                exact mul_left_cancel₀ hk_pos.ne' hm
            obtain ⟨ho, h1, h2, hnorm⟩ := heq.1 hs_eq
            refine Sticker.ext (funext fun a ↦ ?_) ?_
            · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_centerEdge_pos,
                orbitToSticker_centerEdge_pos, rotVec_add, rotVec_add, rotVec_smul, rotVec_smul,
                rotVec_smul]
              dsimp only; rw [ho a, h1 a, h2 a]
            · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_centerEdge_norm,
                orbitToSticker_centerEdge_norm]
              exact hnorm
          · have hs_ne : q.secondVec f.axis ≠ f.sign := fun h ↦ hm (by
              rcases hvals with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ | ⟨ho, h1, _⟩
              · exact (f.sign_ne_zero (h2 ▸ h).symm).elim
              · exact (f.sign_ne_zero (h2 ▸ h).symm).elim
              · rw [orbitToSticker_centerEdge_pos, hsc, hjk]; dsimp only
                rw [ho, h1, h, mul_zero, mul_zero, zero_add, zero_add, mul_comm])
            rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
        · rw [ite_eq_right hik, ite_eq_right hjk]
          have hne1 : orbitDist n p.1.1.1.1 ≠ orbitDist n k.1 := fun h ↦ hik (orbitDist_inj h)
          have hne2 : orbitDist n p.1.2.1.1 ≠ orbitDist n k.1 := fun h ↦ hjk (orbitDist_inj h)
          have hm : (orbitToSticker hn (.centerEdge p q)).pos f.axis ≠
              sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by
            rw [orbitToSticker_centerEdge_pos, hsc]; dsimp only
            rcases hvals with ⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩
            · rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero]
              rcases ho with ha | ha
              all_goals rcases hfs with hf1 | hf1
              all_goals rw [ha, hf1]
              all_goals omega
            · rw [ho, h2, mul_zero, mul_zero, zero_add, add_zero]
              rcases h1 with ha | ha
              all_goals rcases hfs with hf1 | hf1
              all_goals rw [ha, hf1]
              all_goals omega
            · rw [ho, h1, mul_zero, mul_zero, zero_add, zero_add]
              rcases h2 with ha | ha
              all_goals rcases hfs with hf1 | hf1
              all_goals rw [ha, hf1]
              all_goals omega
          exact sliceTurn_apply_of_not_mem hm
    | fixedCenter hodd g =>
      rw [sliceOrbitPerm_pos_fixedCenter n f k hk0]
      have hm : (orbitToSticker hn (.fixedCenter hodd g)).pos f.axis ≠
          sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by
        rw [orbitToSticker_fixedCenter_pos, hsc]; dsimp only
        have hv : g.normalVec f.axis = 0 ∨ g.normalVec f.axis = 1 ∨ g.normalVec f.axis = -1 := by
          cases g
          all_goals cases f
          all_goals decide
        rcases hv with h1 | h1 | h1
        all_goals rcases hfs with hf1 | hf1
        all_goals rw [h1, hf1]
        all_goals omega
      exact sliceTurn_apply_of_not_mem hm

@[simp] theorem sliceOrbitPerm_eq_conj {n : ℕ} (hn : 2 ≤ n) (f : Face) (k : Fin (n / 2)) :
    (orbitPermEquiv hn).symm (sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩) =
      sliceOrbitPerm n f k := by
  apply Equiv.Perm.ext; intro x
  rw [orbitPermEquiv_symm_apply, sliceTurn_orbitToSticker hn f k x, stickerToOrbit_orbitToSticker]

theorem sliceTurn_eq_orbitPermEquiv {n : ℕ} (hn : 2 ≤ n) (f : Face) (k : Fin (n / 2)) :
    sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ =
      orbitPermEquiv hn (sliceOrbitPerm n f k) :=
  (orbitPermEquiv hn).symm_apply_eq.mp (sliceOrbitPerm_eq_conj hn f k)

/-- Equivariance of the central slice turn (`Odd n`) with `midSliceOrbitPerm`. -/
theorem midSliceTurn_orbitToSticker {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (f : Face)
    (x : OrbitSticker n) :
    sliceTurn n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩ (orbitToSticker (by omega) x) =
      orbitToSticker (by omega) (midSliceOrbitPerm n f x) := by
  have h2n : 2 ≤ n := by omega
  let R : ℤ := (n : ℤ) - 1
  have hR : 0 < R := by dsimp only [R]; omega
  have hd_mid : orbitDist n (n / 2) = 0 := by
    obtain ⟨m, rfl⟩ := hodd; rw [orbitDist_def]; omega
  have hsc : sliceCoord n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩ = 0 := by
    rw [sliceCoord_eq_sign_mul_orbitDist, hd_mid, mul_zero]
  cases x with
  | corner s =>
    rw [midSliceOrbitPerm_corner]
    have hm : (orbitToSticker h2n (.corner s)).pos f.axis ≠
        sliceCoord n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩ := by
      rw [orbitToSticker_corner_pos, hsc]; dsimp only
      rcases cornerPos_vec_cases s.1 f.axis with hv | hv
      all_goals rw [hv]
      all_goals omega
    exact sliceTurn_apply_of_not_mem hm
  | singleEdge hodd' s =>
    rw [midSliceOrbitPerm_singleEdge]
    have heq := singleEdge_mid_equiv f s
    by_cases hm : (orbitToSticker h2n (.singleEdge hodd' s)).pos f.axis =
        sliceCoord n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩
    · have hs_eq : s.1.vec f.axis = 0 := by
        rw [orbitToSticker_singleEdge_pos, hsc, mul_eq_zero] at hm
        exact hm.resolve_left hR.ne'
      obtain ⟨hv, hnorm⟩ := heq.1 hs_eq
      refine Sticker.ext (funext fun a ↦ ?_) ?_
      · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_singleEdge_pos,
          orbitToSticker_singleEdge_pos, rotVec_smul]
        exact congrArg (R * ·) (hv a)
      · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_singleEdge_norm,
          orbitToSticker_singleEdge_norm]
        exact hnorm
    · have hs_ne : s.1.vec f.axis ≠ 0 := fun h ↦ hm (by
        rw [orbitToSticker_singleEdge_pos, hsc]; dsimp only; rw [h, mul_zero])
      rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
  | coupledEdge i s =>
    rw [midSliceOrbitPerm_coupledEdge]
    have hd_pos : 0 < orbitDist n i.1.1 := orbitDist_coupledSlice_pos i
    have hm : (orbitToSticker h2n (.coupledEdge i s)).pos f.axis ≠
        sliceCoord n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩ := by
      rw [orbitToSticker_coupledEdge_pos, hsc]; dsimp only
      rcases coupledEdge_vec_vals s.1 f.axis with ⟨ho, hi⟩ | ⟨ho, hi⟩
      · rw [ho, mul_zero, zero_add]
        rcases hi with h1 | h1
        all_goals rw [h1]
        all_goals omega
      · rw [hi, mul_zero, add_zero]
        rcases ho with h1 | h1
        all_goals rw [h1]
        all_goals omega
    exact sliceTurn_apply_of_not_mem hm
  | centerCorner i p =>
    rw [midSliceOrbitPerm_centerCorner]
    have hd_pos : 0 < orbitDist n i.1.1 := orbitDist_coupledSlice_pos i
    have hm : (orbitToSticker h2n (.centerCorner i p)).pos f.axis ≠
        sliceCoord n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩ := by
      rw [orbitToSticker_centerCorner_pos, hsc]; dsimp only
      rcases centerCorner_vec_vals p f.axis with ⟨ho, hi⟩ | ⟨ho, hi⟩
      · rw [ho, mul_zero, zero_add]
        rcases hi with h1 | h1
        all_goals rw [h1]
        all_goals omega
      · rw [hi, mul_zero, add_zero]
        rcases ho with h1 | h1
        all_goals rw [h1]
        all_goals omega
    exact sliceTurn_apply_of_not_mem hm
  | centerEdge p q =>
    rw [midSliceOrbitPerm_centerEdge]
    have hi_pos : 0 < orbitDist n p.1.1.1.1 := orbitDist_coupledSlice_pos p.1.1
    have hj_eq_zero : orbitDist n p.1.2.1.1 = 0 ↔ p.1.2.1.1 = n / 2 :=
      (orbitDist_centerSlice_eq_zero_iff p.1.2).trans (and_iff_right hodd)
    have hvals := centerEdge_vec_vals q f.axis
    by_cases hjm : p.1.2.1.1 = n / 2
    · rw [ite_eq_left hjm]
      have hj0 : orbitDist n p.1.2.1.1 = 0 := hj_eq_zero.mpr hjm
      have heq := centerEdge_mid_equiv f q
      by_cases hm : (orbitToSticker h2n (.centerEdge p q)).pos f.axis =
          sliceCoord n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩
      · have hs_eq : q.outerVec f.axis = 0 ∧ q.firstVec f.axis = 0 := by
          rw [orbitToSticker_centerEdge_pos, hsc] at hm
          dsimp only at hm
          rw [hj0, zero_mul, add_zero] at hm
          rcases hvals with ⟨ho, h1, _⟩ | ⟨ho, h1, _⟩ | ⟨ho, h1, _⟩
          · rw [h1, mul_zero, add_zero] at hm
            exfalso
            rcases ho with ha | ha
            all_goals rw [ha] at hm
            all_goals omega
          · rw [ho, mul_zero, zero_add] at hm
            exfalso
            rcases h1 with ha | ha
            all_goals rw [ha] at hm
            all_goals omega
          · exact ⟨ho, h1⟩
        obtain ⟨ho, h1, h2, hnorm⟩ := heq.1 hs_eq
        refine Sticker.ext (funext fun a ↦ ?_) ?_
        · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_centerEdge_pos,
            orbitToSticker_centerEdge_pos, rotVec_add, rotVec_add, rotVec_smul, rotVec_smul,
            rotVec_smul]
          dsimp only; rw [ho a, h1 a, h2 a]
        · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_centerEdge_norm,
            orbitToSticker_centerEdge_norm]
          exact hnorm
      · have hs_ne : ¬(q.outerVec f.axis = 0 ∧ q.firstVec f.axis = 0) := fun h ↦ hm (by
          rw [orbitToSticker_centerEdge_pos, hsc, hj0]; dsimp only
          rw [h.1, h.2, mul_zero, mul_zero, zero_mul, add_zero, add_zero])
        rw [sliceTurn_apply_of_not_mem hm, heq.2 hs_ne]
    · rw [ite_eq_right hjm]
      have hj_pos : 0 < orbitDist n p.1.2.1.1 := by
        have hnn := orbitDist_centerSlice_nonneg p.1.2
        have hnz : orbitDist n p.1.2.1.1 ≠ 0 := mt hj_eq_zero.mp hjm
        omega
      have hm : (orbitToSticker h2n (.centerEdge p q)).pos f.axis ≠
          sliceCoord n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩ := by
        rw [orbitToSticker_centerEdge_pos, hsc]; dsimp only
        rcases hvals with ⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩ | ⟨ho, h1, h2⟩
        · rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero]
          rcases ho with ha | ha
          all_goals rw [ha]
          all_goals omega
        · rw [ho, h2, mul_zero, mul_zero, zero_add, add_zero]
          rcases h1 with ha | ha
          all_goals rw [ha]
          all_goals omega
        · rw [ho, h1, mul_zero, mul_zero, zero_add, zero_add]
          rcases h2 with ha | ha
          all_goals rw [ha]
          all_goals omega
      exact sliceTurn_apply_of_not_mem hm
  | fixedCenter hodd' g =>
    rw [midSliceOrbitPerm_fixedCenter]
    by_cases hm : (orbitToSticker h2n (.fixedCenter hodd' g)).pos f.axis =
        sliceCoord n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩
    · refine Sticker.ext (funext fun a ↦ ?_) ?_
      · rw [sliceTurn_apply_of_mem_pos hm, orbitToSticker_fixedCenter_pos,
          orbitToSticker_fixedCenter_pos, rotVec_smul, rotVec_normalVec]
      · rw [sliceTurn_apply_of_mem_norm hm, orbitToSticker_fixedCenter_norm,
          orbitToSticker_fixedCenter_norm]
    · have hg : g = f ∨ g = f.opp := by
        have hgn : g.normalVec f.axis ≠ 0 := fun h0 ↦ hm (by
          rw [orbitToSticker_fixedCenter_pos, hsc]; dsimp only; rw [h0, mul_zero])
        revert hgn
        cases f
        all_goals cases g
        all_goals decide
      have hrot : rotFace f g = g := by
        rcases hg with hgf | hgf
        · rw [hgf, rotFace_self]
        · rw [hgf]
          cases f
          all_goals rfl
      rw [sliceTurn_apply_of_not_mem hm, hrot]

@[simp] theorem midSliceOrbitPerm_eq_conj {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (f : Face) :
    (orbitPermEquiv (by omega)).symm
      (sliceTurn n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩) =
      midSliceOrbitPerm n f := by
  apply Equiv.Perm.ext; intro x
  rw [orbitPermEquiv_symm_apply, midSliceTurn_orbitToSticker hn hodd f x,
    stickerToOrbit_orbitToSticker]

theorem midSliceTurn_eq_orbitPermEquiv {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (f : Face) :
    sliceTurn n f ⟨n / 2, Nat.div_lt_self (by omega) one_lt_two⟩ =
      orbitPermEquiv (by omega) (midSliceOrbitPerm n f) :=
  (orbitPermEquiv (by omega)).symm_apply_eq.mp (midSliceOrbitPerm_eq_conj hn hodd f)

/-! ### Whole-Cube Rotation Normality and Central-Slice Reconciliation -/

/-- Conjugating any element of `CubeGroup n` by `wholeRot n f` remains in `CubeGroup n`. -/
theorem wholeRot_conj_mem_cubeGroup {n : ℕ} (f : Face) {g : Equiv.Perm (Sticker n)}
    (hg : g ∈ CubeGroup n) :
    wholeRot n f * g * (wholeRot n f)⁻¹ ∈ CubeGroup n := by
  rw [cubeGroup_eq_closure] at hg ⊢
  induction hg using Subgroup.closure_induction with
  | mem ρ hρ =>
    obtain ⟨g', k, rfl⟩ := hρ
    rw [wholeRot_conj_sliceTurn]
    exact Subgroup.subset_closure ⟨rotFace f g', k, rfl⟩
  | one => simp
  | mul x y _ _ ihx ihy =>
    have heq : wholeRot n f * (x * y) * (wholeRot n f)⁻¹ =
        (wholeRot n f * x * (wholeRot n f)⁻¹) * (wholeRot n f * y * (wholeRot n f)⁻¹) := by group
    rw [heq]
    exact Subgroup.mul_mem _ ihx ihy
  | inv x _ ihx =>
    have heq : wholeRot n f * x⁻¹ * (wholeRot n f)⁻¹ =
        (wholeRot n f * x * (wholeRot n f)⁻¹)⁻¹ := by group
    rw [heq]
    exact Subgroup.inv_mem _ ihx

/-- Conjugating any element of `CubeGroup n` by `(wholeRot n f)⁻¹` remains in `CubeGroup n`. -/
theorem wholeRot_inv_conj_mem_cubeGroup {n : ℕ} (f : Face) {g : Equiv.Perm (Sticker n)}
    (hg : g ∈ CubeGroup n) :
    (wholeRot n f)⁻¹ * g * wholeRot n f ∈ CubeGroup n := by
  rw [wholeRot_inv]
  have h := wholeRot_conj_mem_cubeGroup f.opp hg
  rwa [wholeRot_inv, Face.opp_opp] at h

/-- Every opposite-slice pair `halfSlicePair n f k` lies in `CubeGroup n`. -/
theorem halfSlicePair_mem_cubeGroup (n : ℕ) (f : Face) (k : Fin (n / 2)) :
    halfSlicePair n f k ∈ CubeGroup n := by
  rw [halfSlicePair_def]
  exact (CubeGroup n).mul_mem (sliceTurn_mem_cubeGroup n f k)
    ((CubeGroup n).inv_mem (sliceTurn_mem_cubeGroup n f.opp k))

/-- On an odd cube, `(wholeRot n f)⁻¹ * sliceTurn n f ⟨n / 2, _⟩` equals a product of
non-central slice turns and therefore lies in `CubeGroup n`. -/
theorem wholeRot_inv_mul_midSliceTurn_mem_cubeGroup {n : ℕ} (hodd : Odd n) (f : Face) :
    (wholeRot n f)⁻¹ * sliceTurn n f ⟨n / 2, Nat.div_lt_self hodd.pos one_lt_two⟩ ∈
      CubeGroup n := by
  have heq : (wholeRot n f)⁻¹ * sliceTurn n f ⟨n / 2, Nat.div_lt_self hodd.pos one_lt_two⟩ =
      (((List.finRange (n / 2)).map (halfSlicePair n f)).prod)⁻¹ := by
    have hw := wholeRot_eq_prod_slices hodd f
    have hmul : (wholeRot n f)⁻¹ * wholeRot n f = 1 := inv_mul_cancel _
    calc (wholeRot n f)⁻¹ * sliceTurn n f ⟨n / 2, Nat.div_lt_self hodd.pos one_lt_two⟩
        = (wholeRot n f)⁻¹ * (wholeRot n f * (((List.finRange (n / 2)).map
            (halfSlicePair n f)).prod)⁻¹) := by
          congr 1
          rw [hw, mul_assoc, mul_inv_cancel, mul_one]
      _ = (((List.finRange (n / 2)).map (halfSlicePair n f)).prod)⁻¹ := by
          rw [← mul_assoc, hmul, one_mul]
  rw [heq]
  refine (CubeGroup n).inv_mem ?_
  exact (CubeGroup n).list_prod_mem fun g hg ↦ by
    rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
    exact halfSlicePair_mem_cubeGroup n f k

end RubiksCube

end Papers.arxiv_2112_08602
