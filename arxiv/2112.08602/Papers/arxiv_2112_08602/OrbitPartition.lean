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

public import Papers.arxiv_2112_08602.OrbitTemplates
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi

/-!
# Cubie-Orbit Sticker Partition and Classification Maps

This module defines the disjoint union `RubiksCube.OrbitSticker n` of all sticker slots across
the six cubie-orbit types of an $n \times n \times n$ Rubik's Cube ($n \ge 2$), together with the
forward geometric embedding `RubiksCube.orbitToSticker` and inverse coordinate classifier
`RubiksCube.stickerToOrbit`, plus clean branch equations for both maps.

## Main declarations

- `RubiksCube.OrbitSticker`, `RubiksCube.OrbitStickerSum`, `RubiksCube.orbitStickerSumEquiv`:
  tagged orbit sticker carrier and `Fintype` structure.
- `RubiksCube.orbitDist`, `RubiksCube.coupledSliceOfDist`, `RubiksCube.centerSliceOfDist`:
  inward lattice distance from outer faces and slice-index recovery maps.
- `RubiksCube.orbitToSticker`, `RubiksCube.stickerToOrbit`: mutually inverse geometric maps
  between `OrbitSticker n` and `Sticker n`, with `@[simp]` coordinate and branch lemmas.

## Source correspondence

Corresponds to Section 2 and Section 3.1
(`subsec:sconf_subsets`) of `arXiv:2112.08602` (v1, 2021-12-15).

## Formalization Notes

None in this orbit-partition layer.
-/

public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Orbit Sticker Sum Type and Fintype Instance -/

/-- Tagged disjoint union of all sticker slots across the six cubie-orbit types of an
$n \times n \times n$ Rubik's Cube ($n \ge 2$). -/
inductive OrbitSticker (n : ℕ) : Type
  | corner (s : CornerSticker)
  | singleEdge (hodd : Odd n) (s : SingleEdgeSticker)
  | coupledEdge (i : CoupledSliceIdx n) (s : CoupledEdgeSticker)
  | centerCorner (i : CoupledSliceIdx n) (p : CenterCornerPos)
  | centerEdge (p : CenterEdgeOrbitIdx n) (q : CenterEdgePos)
  | fixedCenter (hodd : Odd n) (f : Face)
  deriving DecidableEq

/-- Explicit sum-type decomposition of `OrbitSticker n`. -/
abbrev OrbitStickerSum (n : ℕ) : Type :=
  CornerSticker ⊕
    ({ _u : Fin 1 // Odd n } × SingleEdgeSticker) ⊕
    (CoupledSliceIdx n × CoupledEdgeSticker) ⊕
    (CoupledSliceIdx n × CenterCornerPos) ⊕
    (CenterEdgeOrbitIdx n × CenterEdgePos) ⊕
    ({ _u : Fin 1 // Odd n } × Face)

/-- Equivalence between `OrbitSticker n` and `OrbitStickerSum n`. -/
def orbitStickerSumEquiv (n : ℕ) : OrbitSticker n ≃ OrbitStickerSum n where
  toFun
    | .corner s => Sum.inl s
    | .singleEdge hodd s => Sum.inr (Sum.inl (⟨0, hodd⟩, s))
    | .coupledEdge i s => Sum.inr (Sum.inr (Sum.inl (i, s)))
    | .centerCorner i p => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, p))))
    | .centerEdge p q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, q)))))
    | .fixedCenter hodd f => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨0, hodd⟩, f)))))
  invFun
    | Sum.inl s => .corner s
    | Sum.inr (Sum.inl (h, s)) => .singleEdge h.2 s
    | Sum.inr (Sum.inr (Sum.inl (i, s))) => .coupledEdge i s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, p)))) => .centerCorner i p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, q))))) => .centerEdge p q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (h, f))))) => .fixedCenter h.2 f
  left_inv x := by
    cases x
    all_goals rfl
  right_inv y := by
    rcases y with s | ⟨⟨u, _⟩, s⟩ | ⟨i, s⟩ | ⟨i, p⟩ | ⟨p, q⟩ | ⟨⟨u, _⟩, f⟩
    · rfl
    · fin_cases u; rfl
    · rfl
    · rfl
    · rfl
    · fin_cases u; rfl

instance instFintypeOrbitSticker (n : ℕ) : Fintype (OrbitSticker n) :=
  have : Decidable (Odd n) := decidable_of_iff (n % 2 = 1) Nat.odd_iff.symm
  Fintype.ofEquiv (OrbitStickerSum n) (orbitStickerSumEquiv n).symm

/-! ### Slice Distance Coordinates and Helper Lemmas -/

/-- Unsigned inward lattice distance `(n - 1) - 2k` of the `k`-th slice from an outer face. -/
def orbitDist (n : ℕ) (k : ℕ) : ℤ :=
  (n : ℤ) - 1 - 2 * (k : ℤ)

theorem orbitDist_def (n : ℕ) (k : ℕ) : orbitDist n k = (n : ℤ) - 1 - 2 * (k : ℤ) := by
  rfl

@[simp]
theorem sliceCoord_eq_sign_mul_orbitDist (n : ℕ) (f : Face) (k : Fin n) :
    sliceCoord n f k = f.sign * orbitDist n k.1 := by
  rw [sliceCoord_def, orbitDist_def]

@[simp]
theorem orbitDist_zero (n : ℕ) : orbitDist n 0 = (n : ℤ) - 1 := by
  simp [orbitDist_def]

theorem orbitDist_coupledSlice_pos {n : ℕ} (i : CoupledSliceIdx n) :
    0 < orbitDist n i.1.1 := by
  have hi := i.1.2
  rw [orbitDist_def]
  omega

theorem orbitDist_coupledSlice_lt {n : ℕ} (i : CoupledSliceIdx n) :
    orbitDist n i.1.1 < (n : ℤ) - 1 := by
  have hi := i.2
  rw [orbitDist_def]
  omega

theorem orbitDist_centerSlice_nonneg {n : ℕ} (j : CenterSliceIdx n) :
    0 ≤ orbitDist n j.1.1 := by
  have hj := j.1.2
  rw [orbitDist_def]
  omega

theorem orbitDist_centerSlice_lt {n : ℕ} (j : CenterSliceIdx n) :
    orbitDist n j.1.1 < (n : ℤ) - 1 := by
  have hj := j.2
  rw [orbitDist_def]
  omega

theorem orbitDist_centerSlice_eq_zero_iff {n : ℕ} (j : CenterSliceIdx n) :
    orbitDist n j.1.1 = 0 ↔ Odd n ∧ j.1.1 = n / 2 := by
  have hj := j.1.2
  rw [orbitDist_def, Nat.odd_iff]
  omega

theorem orbitDist_inj {n k₁ k₂ : ℕ} (h : orbitDist n k₁ = orbitDist n k₂) : k₁ = k₂ := by
  rw [orbitDist_def, orbitDist_def] at h
  omega

theorem orbitDist_centerEdge_ne {n : ℕ} (p : CenterEdgeOrbitIdx n) :
    orbitDist n p.1.1.1.1 ≠ orbitDist n p.1.2.1.1 :=
  fun h ↦ p.2 (orbitDist_inj h)

private lemma coord_mem_sign {n : ℕ} (hn : 2 ≤ n) {z : ℤ} (hz : z = 1 ∨ z = -1) :
    ∃ k : Fin n, ((n : ℤ) - 1) * z = gridCoord n k := by
  rcases hz with rfl | rfl
  · refine ⟨⟨n - 1, by omega⟩, ?_⟩
    simp only [gridCoord_def]; omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [gridCoord_def]; omega

private lemma coord_mem_zero_of_odd {n : ℕ} (hodd : Odd n) :
    ∃ k : Fin n, (0 : ℤ) = gridCoord n k := by
  obtain ⟨m, rfl⟩ := hodd
  refine ⟨⟨m, by omega⟩, ?_⟩
  simp only [gridCoord_def]; omega

private lemma coord_mem_orbitDist_mul_sign {n : ℕ} {k : ℕ} (hk : k < n) {z : ℤ}
    (hz : z = 1 ∨ z = -1) :
    ∃ j : Fin n, orbitDist n k * z = gridCoord n j := by
  rcases hz with rfl | rfl
  · refine ⟨⟨n - 1 - k, by omega⟩, ?_⟩
    simp only [orbitDist_def, gridCoord_def]; omega
  · refine ⟨⟨k, hk⟩, ?_⟩
    simp only [orbitDist_def, gridCoord_def]; omega

/-- Each coordinate of a corner position vector lies in `{+1, -1}`. -/
theorem cornerPos_vec_cases (c : CornerPos) (a : Axis) :
    c.vec a = 1 ∨ c.vec a = -1 := by
  rcases c with ⟨b₁, b₂, b₃⟩
  cases b₁
  all_goals cases b₂
  all_goals cases b₃
  all_goals cases a
  all_goals decide

/-- Each coordinate of a single-edge position vector lies in `{0, +1, -1}`. -/
theorem singleEdgePos_vec_cases (e : SingleEdgePos) (a : Axis) :
    e.vec a = 0 ∨ e.vec a = 1 ∨ e.vec a = -1 := by
  rcases e with ⟨a₀, b₁, b₂⟩
  cases a₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals cases a
  all_goals decide

/-- Coordinate dichotomy for coupled-edge `(outerVec, innerVec)` along axis `a`. -/
theorem coupledEdge_vec_vals (s : CoupledEdgePos) (a : Axis) :
    (s.outerVec a = 0 ∧ (s.innerVec a = 1 ∨ s.innerVec a = -1)) ∨
    ((s.outerVec a = 1 ∨ s.outerVec a = -1) ∧ s.innerVec a = 0) := by
  rcases s with ⟨a₀, b₀, b₁, b₂⟩
  cases a₀
  all_goals cases b₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals cases a
  all_goals decide

/-- Coordinate dichotomy for center-corner `(outerVec, innerVec)` along axis `a`. -/
theorem centerCorner_vec_vals (p : CenterCornerPos) (a : Axis) :
    (p.outerVec a = 0 ∧ (p.innerVec a = 1 ∨ p.innerVec a = -1)) ∨
    ((p.outerVec a = 1 ∨ p.outerVec a = -1) ∧ p.innerVec a = 0) := by
  rcases p with ⟨g, q⟩
  cases g
  all_goals fin_cases q
  all_goals cases a
  all_goals decide

/-- Coordinate trichotomy for center-edge `(outerVec, firstVec, secondVec)` along axis `a`. -/
theorem centerEdge_vec_vals (q : CenterEdgePos) (a : Axis) :
    ((q.outerVec a = 1 ∨ q.outerVec a = -1) ∧ q.firstVec a = 0 ∧ q.secondVec a = 0) ∨
    (q.outerVec a = 0 ∧ (q.firstVec a = 1 ∨ q.firstVec a = -1) ∧ q.secondVec a = 0) ∨
    (q.outerVec a = 0 ∧ q.firstVec a = 0 ∧ (q.secondVec a = 1 ∨ q.secondVec a = -1)) := by
  rcases q with ⟨g, r⟩
  cases g
  all_goals fin_cases r
  all_goals cases a
  all_goals decide

private lemma coupledEdge_vec_coord_mem {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (e : CoupledEdgePos) (a : Axis) :
    ∃ k : Fin n, ((n : ℤ) - 1) * e.outerVec a + orbitDist n i.1.1 * e.innerVec a =
      gridCoord n k := by
  have hi_lt : i.1.1 < n := Nat.lt_of_lt_of_le i.1.2 (Nat.div_le_self n 2)
  rcases e with ⟨a₀, b₀, b₁, b₂⟩
  by_cases ha : a = a₀
  · subst ha
    have hout : CoupledEdgePos.outerVec (a, b₀, b₁, b₂) a = 0 := by
      cases a
      all_goals rfl
    have hin : CoupledEdgePos.innerVec (a, b₀, b₁, b₂) a = signOfBool b₀ := by
      cases a
      all_goals rfl
    rw [hout, hin, mul_zero, zero_add]
    exact coord_mem_orbitDist_mul_sign hi_lt (by
      cases b₀
      all_goals decide)
  · have hin : CoupledEdgePos.innerVec (a₀, b₀, b₁, b₂) a = 0 := by
      cases a₀
      all_goals cases a
      all_goals first | exact absurd rfl ha | rfl
    have hout : CoupledEdgePos.outerVec (a₀, b₀, b₁, b₂) a = 1 ∨
        CoupledEdgePos.outerVec (a₀, b₀, b₁, b₂) a = -1 := by
      cases a₀
      all_goals cases a
      all_goals cases b₀
      all_goals cases b₁
      all_goals cases b₂
      all_goals first | contradiction | decide
    rw [hin, mul_zero, add_zero]
    exact coord_mem_sign hn hout

private lemma centerCorner_vec_coord_mem {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (p : CenterCornerPos) (a : Axis) :
    ∃ k : Fin n, ((n : ℤ) - 1) * p.outerVec a + orbitDist n i.1.1 * p.innerVec a =
      gridCoord n k := by
  have hi_lt : i.1.1 < n := Nat.lt_of_lt_of_le i.1.2 (Nat.div_le_self n 2)
  rcases p with ⟨f, q⟩
  rcases f.axis_cases a with rfl | rfl | rfl
  · have hout : CenterCornerPos.outerVec (f, q) f.axis = f.sign := by
      cases f
      all_goals rfl
    have hin : CenterCornerPos.innerVec (f, q) f.axis = 0 := by
      cases f
      all_goals fin_cases q
      all_goals rfl
    rw [hout, hin, mul_zero, add_zero]
    exact coord_mem_sign hn f.sign_eq_one_or_neg_one
  · have hout : CenterCornerPos.outerVec (f, q) f.axisU = 0 := by
      cases f
      all_goals rfl
    have hin : CenterCornerPos.innerVec (f, q) f.axisU = 1 ∨
        CenterCornerPos.innerVec (f, q) f.axisU = -1 := by
      cases f
      all_goals fin_cases q
      all_goals decide
    rw [hout, mul_zero, zero_add]
    exact coord_mem_orbitDist_mul_sign hi_lt hin
  · have hout : CenterCornerPos.outerVec (f, q) f.axisV = 0 := by
      cases f
      all_goals rfl
    have hin : CenterCornerPos.innerVec (f, q) f.axisV = 1 ∨
        CenterCornerPos.innerVec (f, q) f.axisV = -1 := by
      cases f
      all_goals fin_cases q
      all_goals decide
    rw [hout, mul_zero, zero_add]
    exact coord_mem_orbitDist_mul_sign hi_lt hin

private lemma centerEdge_vec_coord_mem {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n)
    (q : CenterEdgePos) (a : Axis) :
    ∃ k : Fin n,
      ((n : ℤ) - 1) * q.outerVec a + orbitDist n p.1.1.1.1 * q.firstVec a +
        orbitDist n p.1.2.1.1 * q.secondVec a = gridCoord n k := by
  have hi_lt : p.1.1.1.1 < n := Nat.lt_of_lt_of_le p.1.1.1.2 (Nat.div_le_self n 2)
  have hj_lt : p.1.2.1.1 < n := by have := p.1.2.1.2; omega
  rcases q with ⟨f, r⟩
  rcases f.axis_cases a with rfl | rfl | rfl
  · have h1 : CenterEdgePos.outerVec (f, r) f.axis = f.sign := by
      cases f
      all_goals rfl
    have h2 : CenterEdgePos.firstVec (f, r) f.axis = 0 := by
      cases f
      all_goals fin_cases r
      all_goals rfl
    have h3 : CenterEdgePos.secondVec (f, r) f.axis = 0 := by
      cases f
      all_goals fin_cases r
      all_goals rfl
    rw [h1, h2, h3, mul_zero, mul_zero, add_zero, add_zero]
    exact coord_mem_sign hn f.sign_eq_one_or_neg_one
  · have h1 : CenterEdgePos.outerVec (f, r) f.axisU = 0 := by
      cases f
      all_goals rfl
    have h23 :
        (CenterEdgePos.secondVec (f, r) f.axisU = 0 ∧
          (CenterEdgePos.firstVec (f, r) f.axisU = 1 ∨
            CenterEdgePos.firstVec (f, r) f.axisU = -1)) ∨
        (CenterEdgePos.firstVec (f, r) f.axisU = 0 ∧
          (CenterEdgePos.secondVec (f, r) f.axisU = 1 ∨
            CenterEdgePos.secondVec (f, r) f.axisU = -1)) := by
      cases f
      all_goals fin_cases r
      all_goals decide
    rcases h23 with ⟨h3, h2⟩ | ⟨h2, h3⟩
    · rw [h1, h3, mul_zero, zero_add, mul_zero, add_zero]
      exact coord_mem_orbitDist_mul_sign hi_lt h2
    · rw [h1, h2, mul_zero, mul_zero, add_zero, zero_add]
      exact coord_mem_orbitDist_mul_sign hj_lt h3
  · have h1 : CenterEdgePos.outerVec (f, r) f.axisV = 0 := by
      cases f
      all_goals rfl
    have h23 :
        (CenterEdgePos.secondVec (f, r) f.axisV = 0 ∧
          (CenterEdgePos.firstVec (f, r) f.axisV = 1 ∨
            CenterEdgePos.firstVec (f, r) f.axisV = -1)) ∨
        (CenterEdgePos.firstVec (f, r) f.axisV = 0 ∧
          (CenterEdgePos.secondVec (f, r) f.axisV = 1 ∨
            CenterEdgePos.secondVec (f, r) f.axisV = -1)) := by
      cases f
      all_goals fin_cases r
      all_goals decide
    rcases h23 with ⟨h3, h2⟩ | ⟨h2, h3⟩
    · rw [h1, h3, mul_zero, zero_add, mul_zero, add_zero]
      exact coord_mem_orbitDist_mul_sign hi_lt h2
    · rw [h1, h2, mul_zero, mul_zero, add_zero, zero_add]
      exact coord_mem_orbitDist_mul_sign hj_lt h3

/-! ### Forward Map `orbitToSticker` -/

/-- Maps each tagged orbit sticker in `OrbitSticker n` to its 3D sticker in `Sticker n`. -/
def orbitToSticker {n : ℕ} (hn : 2 ≤ n) : OrbitSticker n → Sticker n
  | .corner s =>
    { pos := fun a ↦ ((n : ℤ) - 1) * s.1.vec a
      norm := cornerStickerFace s
      coord_mem := fun a ↦ coord_mem_sign hn (cornerPos_vec_cases s.1 a)
      on_face := by
        have h : s.1.vec (cornerStickerFace s).axis = (cornerStickerFace s).sign := by
          rcases s with ⟨⟨bx, by_, bz⟩, o⟩
          cases bx
          all_goals cases by_
          all_goals cases bz
          all_goals fin_cases o
          all_goals rfl
        rw [h, mul_comm] }
  | .singleEdge hodd s =>
    { pos := fun a ↦ ((n : ℤ) - 1) * s.1.vec a
      norm := singleEdgeStickerFace s
      coord_mem := fun a ↦ by
        rcases singleEdgePos_vec_cases s.1 a with h0 | h1 | hm1
        · rw [h0, mul_zero]; exact coord_mem_zero_of_odd hodd
        · exact coord_mem_sign hn (Or.inl h1)
        · exact coord_mem_sign hn (Or.inr hm1)
      on_face := by
        have h : s.1.vec (singleEdgeStickerFace s).axis = (singleEdgeStickerFace s).sign := by
          rcases s with ⟨⟨a₀, b₁, b₂⟩, o⟩
          cases a₀
          all_goals cases b₁
          all_goals cases b₂
          all_goals fin_cases o
          all_goals rfl
        rw [h, mul_comm] }
  | .coupledEdge i s =>
    { pos := fun a ↦ ((n : ℤ) - 1) * s.1.outerVec a + orbitDist n i.1.1 * s.1.innerVec a
      norm := coupledEdgeStickerFace s
      coord_mem := coupledEdge_vec_coord_mem hn i s.1
      on_face := by
        have hout : s.1.outerVec (coupledEdgeStickerFace s).axis =
            (coupledEdgeStickerFace s).sign := by
          rcases s with ⟨⟨a₀, b₀, b₁, b₂⟩, o⟩
          cases a₀
          all_goals cases b₀
          all_goals cases b₁
          all_goals cases b₂
          all_goals fin_cases o
          all_goals rfl
        have hin : s.1.innerVec (coupledEdgeStickerFace s).axis = 0 := by
          rcases s with ⟨⟨a₀, b₀, b₁, b₂⟩, o⟩
          cases a₀
          all_goals cases b₀
          all_goals cases b₁
          all_goals cases b₂
          all_goals fin_cases o
          all_goals rfl
        rw [hout, hin, mul_zero, add_zero, mul_comm] }
  | .centerCorner i p =>
    { pos := fun a ↦ ((n : ℤ) - 1) * p.outerVec a + orbitDist n i.1.1 * p.innerVec a
      norm := p.1
      coord_mem := centerCorner_vec_coord_mem hn i p
      on_face := by
        rcases p with ⟨f, q⟩
        have hout : CenterCornerPos.outerVec (f, q) f.axis = f.sign := by
          simp [CenterCornerPos.outerVec, Face.normalVec]
        have hin : CenterCornerPos.innerVec (f, q) f.axis = 0 := by
          cases f
          all_goals fin_cases q
          all_goals rfl
        rw [hout, hin, mul_zero, add_zero, mul_comm] }
  | .centerEdge p q =>
    { pos := fun a ↦
        ((n : ℤ) - 1) * q.outerVec a + orbitDist n p.1.1.1.1 * q.firstVec a +
          orbitDist n p.1.2.1.1 * q.secondVec a
      norm := q.1
      coord_mem := centerEdge_vec_coord_mem hn p q
      on_face := by
        rcases q with ⟨f, r⟩
        have h1 : CenterEdgePos.outerVec (f, r) f.axis = f.sign := by
          simp [CenterEdgePos.outerVec, Face.normalVec]
        have h2 : CenterEdgePos.firstVec (f, r) f.axis = 0 := by
          cases f
          all_goals fin_cases r
          all_goals rfl
        have h3 : CenterEdgePos.secondVec (f, r) f.axis = 0 := by
          cases f
          all_goals fin_cases r
          all_goals rfl
        rw [h1, h2, h3, mul_zero, mul_zero, add_zero, add_zero, mul_comm] }
  | .fixedCenter hodd f =>
    { pos := fun a ↦ ((n : ℤ) - 1) * f.normalVec a
      norm := f
      coord_mem := fun a ↦ by
        by_cases ha : a = f.axis
        · subst ha
          simp only [Face.normalVec, ↓reduceIte]
          exact coord_mem_sign hn f.sign_eq_one_or_neg_one
        · simp only [Face.normalVec, ha, ↓reduceIte, mul_zero]
          exact coord_mem_zero_of_odd hodd
      on_face := by simp [Face.normalVec, mul_comm] }

@[simp, grind =]
theorem orbitToSticker_corner_pos {n : ℕ} (hn : 2 ≤ n) (s : CornerSticker) :
    (orbitToSticker hn (.corner s)).pos = fun a ↦ ((n : ℤ) - 1) * s.1.vec a := by
  rfl

@[simp, grind =]
theorem orbitToSticker_corner_norm {n : ℕ} (hn : 2 ≤ n) (s : CornerSticker) :
    (orbitToSticker hn (.corner s)).norm = cornerStickerFace s := by
  rfl

@[simp, grind =]
theorem orbitToSticker_singleEdge_pos {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (s : SingleEdgeSticker) :
    (orbitToSticker hn (.singleEdge hodd s)).pos = fun a ↦ ((n : ℤ) - 1) * s.1.vec a := by
  rfl

@[simp, grind =]
theorem orbitToSticker_singleEdge_norm {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (s : SingleEdgeSticker) :
    (orbitToSticker hn (.singleEdge hodd s)).norm = singleEdgeStickerFace s := by
  rfl

@[simp, grind =]
theorem orbitToSticker_coupledEdge_pos {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (s : CoupledEdgeSticker) :
    (orbitToSticker hn (.coupledEdge i s)).pos =
      fun a ↦ ((n : ℤ) - 1) * s.1.outerVec a + orbitDist n i.1.1 * s.1.innerVec a := by
  rfl

@[simp, grind =]
theorem orbitToSticker_coupledEdge_norm {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (s : CoupledEdgeSticker) :
    (orbitToSticker hn (.coupledEdge i s)).norm = coupledEdgeStickerFace s := by
  rfl

@[simp, grind =]
theorem orbitToSticker_centerCorner_pos {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (p : CenterCornerPos) :
    (orbitToSticker hn (.centerCorner i p)).pos =
      fun a ↦ ((n : ℤ) - 1) * p.outerVec a + orbitDist n i.1.1 * p.innerVec a := by
  rfl

@[simp, grind =]
theorem orbitToSticker_centerCorner_norm {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (p : CenterCornerPos) :
    (orbitToSticker hn (.centerCorner i p)).norm = p.1 := by
  rfl

@[simp, grind =]
theorem orbitToSticker_centerEdge_pos {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n)
    (q : CenterEdgePos) :
    (orbitToSticker hn (.centerEdge p q)).pos =
      fun a ↦ ((n : ℤ) - 1) * q.outerVec a + orbitDist n p.1.1.1.1 * q.firstVec a +
        orbitDist n p.1.2.1.1 * q.secondVec a := by
  rfl

@[simp, grind =]
theorem orbitToSticker_centerEdge_norm {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n)
    (q : CenterEdgePos) :
    (orbitToSticker hn (.centerEdge p q)).norm = q.1 := by
  rfl

@[simp, grind =]
theorem orbitToSticker_fixedCenter_pos {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (f : Face) :
    (orbitToSticker hn (.fixedCenter hodd f)).pos = fun a ↦ ((n : ℤ) - 1) * f.normalVec a := by
  rfl

@[simp, grind =]
theorem orbitToSticker_fixedCenter_norm {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (f : Face) :
    (orbitToSticker hn (.fixedCenter hodd f)).norm = f := by
  rfl

/-! ### Grid Membership and Slice-Index Recovery Helpers -/

theorem odd_of_zero_eq_gridCoord {n : ℕ} (h : ∃ k : Fin n, (0 : ℤ) = gridCoord n k) :
    Odd n := by
  obtain ⟨k, hk⟩ := h
  rw [gridCoord_def] at hk
  rw [Nat.odd_iff]
  omega

theorem mem_gridCoord_of_dot_tangentU {n : ℕ} (s : Sticker n) :
    ∃ k : Fin n, Face.dot s.pos s.norm.tangentU = gridCoord n k := by
  rw [Face.dot_tangentU]
  obtain ⟨k, hk⟩ := s.coord_mem s.norm.axisU
  rw [hk]
  have hs : s.norm.signU = 1 ∨ s.norm.signU = -1 := by
    cases s.norm
    all_goals decide
  rcases hs with h1 | hm1
  · exact ⟨k, by rw [h1, one_mul]⟩
  · exact ⟨⟨n - 1 - k.1, by omega⟩, by rw [hm1, neg_one_mul, gridCoord_rev]⟩

theorem mem_gridCoord_of_dot_tangentV {n : ℕ} (s : Sticker n) :
    ∃ k : Fin n, Face.dot s.pos s.norm.tangentV = gridCoord n k := by
  rw [Face.dot_tangentV]
  obtain ⟨k, hk⟩ := s.coord_mem s.norm.axisV
  rw [hk]
  have hs : s.norm.signV = 1 ∨ s.norm.signV = -1 := by
    cases s.norm
    all_goals decide
  rcases hs with h1 | hm1
  · exact ⟨k, by rw [h1, one_mul]⟩
  · exact ⟨⟨n - 1 - k.1, by omega⟩, by rw [hm1, neg_one_mul, gridCoord_rev]⟩

theorem abs_dot_tangentU_le {n : ℕ} (s : Sticker n) :
    |Face.dot s.pos s.norm.tangentU| ≤ (n : ℤ) - 1 := by
  obtain ⟨k, hk⟩ := mem_gridCoord_of_dot_tangentU s
  rw [hk]
  exact gridCoord_abs_le n k

theorem abs_dot_tangentV_le {n : ℕ} (s : Sticker n) :
    |Face.dot s.pos s.norm.tangentV| ≤ (n : ℤ) - 1 := by
  obtain ⟨k, hk⟩ := mem_gridCoord_of_dot_tangentV s
  rw [hk]
  exact gridCoord_abs_le n k

/-- Recovers `CoupledSliceIdx n` from a positive non-boundary grid distance `0 < d < n - 1`. -/
def coupledSliceOfDist {n : ℕ} {d : ℤ} (hgrid : ∃ k : Fin n, d = gridCoord n k)
    (hpos : 0 < d) (hlt : d < (n : ℤ) - 1) : CoupledSliceIdx n :=
  ⟨⟨(((n : ℤ) - 1 - d) / 2).toNat, by
      obtain ⟨k, rfl⟩ := hgrid
      have hk := k.2
      simp only [gridCoord_def] at hpos hlt ⊢
      omega⟩,
    by
      obtain ⟨k, rfl⟩ := hgrid
      have hk := k.2
      simp only [gridCoord_def] at hpos hlt ⊢
      omega⟩

theorem orbitDist_coupledSliceOfDist {n : ℕ} {d : ℤ}
    (hgrid : ∃ k : Fin n, d = gridCoord n k) (hpos : 0 < d) (hlt : d < (n : ℤ) - 1) :
    orbitDist n (coupledSliceOfDist hgrid hpos hlt).1.1 = d := by
  obtain ⟨k, rfl⟩ := hgrid
  have hk := k.2
  simp only [coupledSliceOfDist, orbitDist_def, gridCoord_def] at hpos hlt ⊢
  omega

/-- Recovers `CenterSliceIdx n` from a nonnegative non-boundary grid distance
`0 ≤ d < n - 1`. -/
def centerSliceOfDist {n : ℕ} {d : ℤ} (hgrid : ∃ k : Fin n, d = gridCoord n k)
    (hnn : 0 ≤ d) (hlt : d < (n : ℤ) - 1) : CenterSliceIdx n :=
  ⟨⟨(((n : ℤ) - 1 - d) / 2).toNat, by
      obtain ⟨k, rfl⟩ := hgrid
      have hk := k.2
      simp only [gridCoord_def] at hnn hlt ⊢
      omega⟩,
    by
      obtain ⟨k, rfl⟩ := hgrid
      have hk := k.2
      simp only [gridCoord_def] at hnn hlt ⊢
      omega⟩

theorem orbitDist_centerSliceOfDist {n : ℕ} {d : ℤ}
    (hgrid : ∃ k : Fin n, d = gridCoord n k) (hnn : 0 ≤ d) (hlt : d < (n : ℤ) - 1) :
    orbitDist n (centerSliceOfDist hgrid hnn hlt).1.1 = d := by
  obtain ⟨k, rfl⟩ := hgrid
  have hk := k.2
  simp only [centerSliceOfDist, orbitDist_def, gridCoord_def] at hnn hlt ⊢
  omega

theorem mem_gridCoord_abs {n : ℕ} {x : ℤ} (hx : ∃ k : Fin n, x = gridCoord n k) :
    ∃ k : Fin n, |x| = gridCoord n k := by
  obtain ⟨k, rfl⟩ := hx
  rcases le_or_gt 0 (gridCoord n k) with h | h
  · exact ⟨k, abs_of_nonneg h⟩
  · exact ⟨⟨n - 1 - k.1, by omega⟩, by rw [abs_of_neg h, gridCoord_rev]⟩

theorem mem_gridCoord_neg {n : ℕ} {x : ℤ} (hx : ∃ k : Fin n, x = gridCoord n k) :
    ∃ k : Fin n, -x = gridCoord n k := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨⟨n - 1 - k.1, by omega⟩, (gridCoord_rev n k).symm⟩

/-! ### Inverse Map `stickerToOrbit` and Branch Equations -/

private def centerEdgeOfSticker {n : ℕ} (s : Sticker n)
    (hu_lt : |Face.dot s.pos s.norm.tangentU| < (n : ℤ) - 1)
    (hv_lt : |Face.dot s.pos s.norm.tangentV| < (n : ℤ) - 1)
    (huv_ne : |Face.dot s.pos s.norm.tangentU| ≠ |Face.dot s.pos s.norm.tangentV|) :
    OrbitSticker n :=
  let R : ℤ := (n : ℤ) - 1
  let f := s.norm
  let u := Face.dot s.pos f.tangentU
  let v := Face.dot s.pos f.tangentV
  have hu_grid : ∃ k : Fin n, u = gridCoord n k := mem_gridCoord_of_dot_tangentU s
  have hv_grid : ∃ k : Fin n, v = gridCoord n k := mem_gridCoord_of_dot_tangentV s
  if hq0 : 0 < u ∧ 0 ≤ v then
    have hu_lt' : u < R := by rw [abs_of_pos hq0.1] at hu_lt; exact hu_lt
    have hv_lt' : v < R := by rw [abs_of_nonneg hq0.2] at hv_lt; exact hv_lt
    let i := coupledSliceOfDist hu_grid hq0.1 hu_lt'
    let j := centerSliceOfDist hv_grid hq0.2 hv_lt'
    have hij : i.1.1 ≠ j.1.1 := fun h ↦ huv_ne (by
      have hi_eq := orbitDist_coupledSliceOfDist hu_grid hq0.1 hu_lt'
      have hj_eq := orbitDist_centerSliceOfDist hv_grid hq0.2 hv_lt'
      calc |u| = u := abs_of_pos hq0.1
        _ = orbitDist n i.1.1 := hi_eq.symm
        _ = orbitDist n j.1.1 := congrArg (orbitDist n) h
        _ = v := hj_eq
        _ = |v| := (abs_of_nonneg hq0.2).symm)
    .centerEdge ⟨(i, j), hij⟩ (f, 0)
  else if hq1 : 0 ≤ u ∧ v < 0 then
    have hnv_pos : 0 < -v := by omega
    have hnv_lt : -v < R := by rw [abs_of_neg hq1.2] at hv_lt; exact hv_lt
    have hu_lt' : u < R := by rw [abs_of_nonneg hq1.1] at hu_lt; exact hu_lt
    let i := coupledSliceOfDist (mem_gridCoord_neg hv_grid) hnv_pos hnv_lt
    let j := centerSliceOfDist hu_grid hq1.1 hu_lt'
    have hij : i.1.1 ≠ j.1.1 := fun h ↦ huv_ne.symm (by
      have hi_eq := orbitDist_coupledSliceOfDist (mem_gridCoord_neg hv_grid) hnv_pos hnv_lt
      have hj_eq := orbitDist_centerSliceOfDist hu_grid hq1.1 hu_lt'
      calc |v| = -v := abs_of_neg hq1.2
        _ = orbitDist n i.1.1 := hi_eq.symm
        _ = orbitDist n j.1.1 := congrArg (orbitDist n) h
        _ = u := hj_eq
        _ = |u| := (abs_of_nonneg hq1.1).symm)
    .centerEdge ⟨(i, j), hij⟩ (f, 1)
  else if hq2 : u < 0 ∧ v ≤ 0 then
    have hnu_pos : 0 < -u := by omega
    have hnv_nn : 0 ≤ -v := by omega
    have hnu_lt : -u < R := by rw [abs_of_neg hq2.1] at hu_lt; exact hu_lt
    have hnv_lt : -v < R := (abs_of_nonpos hq2.2) ▸ hv_lt
    let i := coupledSliceOfDist (mem_gridCoord_neg hu_grid) hnu_pos hnu_lt
    let j := centerSliceOfDist (mem_gridCoord_neg hv_grid) hnv_nn hnv_lt
    have hij : i.1.1 ≠ j.1.1 := fun h ↦ huv_ne (by
      have hi_eq := orbitDist_coupledSliceOfDist (mem_gridCoord_neg hu_grid) hnu_pos hnu_lt
      have hj_eq := orbitDist_centerSliceOfDist (mem_gridCoord_neg hv_grid) hnv_nn hnv_lt
      calc |u| = -u := abs_of_neg hq2.1
        _ = orbitDist n i.1.1 := hi_eq.symm
        _ = orbitDist n j.1.1 := congrArg (orbitDist n) h
        _ = -v := hj_eq
        _ = |v| := (abs_of_nonpos hq2.2).symm)
    .centerEdge ⟨(i, j), hij⟩ (f, 2)
  else
    have hq3 : u ≤ 0 ∧ 0 < v := by
      have hn0 : ¬(u = 0 ∧ v = 0) := fun ⟨hu0, hv0⟩ ↦ huv_ne (by
        change |u| = |v|; rw [hu0, hv0])
      omega
    have hv_lt' : v < R := by rw [abs_of_pos hq3.2] at hv_lt; exact hv_lt
    have hnu_nn : 0 ≤ -u := by omega
    have hnu_lt : -u < R := (abs_of_nonpos hq3.1) ▸ hu_lt
    let i := coupledSliceOfDist hv_grid hq3.2 hv_lt'
    let j := centerSliceOfDist (mem_gridCoord_neg hu_grid) hnu_nn hnu_lt
    have hij : i.1.1 ≠ j.1.1 := fun h ↦ huv_ne.symm (by
      have hi_eq := orbitDist_coupledSliceOfDist hv_grid hq3.2 hv_lt'
      have hj_eq := orbitDist_centerSliceOfDist (mem_gridCoord_neg hu_grid) hnu_nn hnu_lt
      calc |v| = v := abs_of_pos hq3.2
        _ = orbitDist n i.1.1 := hi_eq.symm
        _ = orbitDist n j.1.1 := congrArg (orbitDist n) h
        _ = -u := hj_eq
        _ = |u| := (abs_of_nonpos hq3.1).symm)
    .centerEdge ⟨(i, j), hij⟩ (f, 3)

/-- Inverse classification mapping each 3D `Sticker n` (`2 ≤ n`) to its unique tagged orbit slot
in `OrbitSticker n`. -/
def stickerToOrbit {n : ℕ} (_hn : 2 ≤ n) (s : Sticker n) : OrbitSticker n :=
  let R : ℤ := (n : ℤ) - 1
  let f := s.norm
  let u := Face.dot s.pos f.tangentU
  let v := Face.dot s.pos f.tangentV
  have hu_grid : ∃ k : Fin n, u = gridCoord n k := mem_gridCoord_of_dot_tangentU s
  have hv_grid : ∃ k : Fin n, v = gridCoord n k := mem_gridCoord_of_dot_tangentV s
  have hu_le : |u| ≤ R := abs_dot_tangentU_le s
  have hv_le : |v| ≤ R := abs_dot_tangentV_le s
  if hcorner : |u| = R ∧ |v| = R then
    let c := CornerPos.ofVec s.pos
    .corner (c, c.orientOfAxis f.axis)
  else if hse1 : |u| = R ∧ v = 0 then
    have hodd : Odd n := odd_of_zero_eq_gridCoord (hv_grid.imp fun _ hk ↦ hse1.2 ▸ hk)
    let e := SingleEdgePos.ofVec (Face.ofFrame f (signOfBool (boolOfSign u)) 0 1)
    .singleEdge hodd (e, e.orientOfAxis f.axis)
  else if hse2 : u = 0 ∧ |v| = R then
    have hodd : Odd n := odd_of_zero_eq_gridCoord (hu_grid.imp fun _ hk ↦ hse2.1 ▸ hk)
    let e := SingleEdgePos.ofVec (Face.ofFrame f 0 (signOfBool (boolOfSign v)) 1)
    .singleEdge hodd (e, e.orientOfAxis f.axis)
  else if hce1 : |u| = R ∧ 0 < |v| ∧ |v| < R then
    let i := coupledSliceOfDist (mem_gridCoord_abs hv_grid) hce1.2.1 hce1.2.2
    let e := CoupledEdgePos.ofVecs
      (Face.ofFrame f (signOfBool (boolOfSign u)) 0 1)
      (Face.ofFrame f 0 (signOfBool (boolOfSign v)) 0)
    .coupledEdge i (e, e.orientOfAxis f.axis)
  else if hce2 : 0 < |u| ∧ |u| < R ∧ |v| = R then
    let i := coupledSliceOfDist (mem_gridCoord_abs hu_grid) hce2.1 hce2.2.1
    let e := CoupledEdgePos.ofVecs
      (Face.ofFrame f 0 (signOfBool (boolOfSign v)) 1)
      (Face.ofFrame f (signOfBool (boolOfSign u)) 0 0)
    .coupledEdge i (e, e.orientOfAxis f.axis)
  else if hfc : u = 0 ∧ v = 0 then
    have hodd : Odd n := odd_of_zero_eq_gridCoord (hu_grid.imp fun _ hk ↦ hfc.1 ▸ hk)
    .fixedCenter hodd f
  else if hcc : 0 < |u| ∧ |u| < R ∧ |u| = |v| then
    let i := coupledSliceOfDist (mem_gridCoord_abs hu_grid) hcc.1 hcc.2.1
    .centerCorner i (f, centerCornerQuadOfSigns u v)
  else
    have hu_abs0 : 0 ≤ |u| := abs_nonneg u
    have hv_abs0 : 0 ≤ |v| := abs_nonneg v
    have hu_zero : |u| = 0 ↔ u = 0 := abs_eq_zero
    have hv_zero : |v| = 0 ↔ v = 0 := abs_eq_zero
    have hR : 0 < R := by dsimp only [R]; omega
    have hu_lt : |u| < R := by
      rcases eq_or_lt_of_le hu_le with heq | hlt
      · exfalso
        rcases eq_or_lt_of_le hv_le with heqv | hltv
        · exact hcorner ⟨heq, heqv⟩
        · have hv0 : v = 0 ∨ 0 < |v| := by omega
          rcases hv0 with hv0_eq | hpos
          · exact hse1 ⟨heq, hv0_eq⟩
          · exact hce1 ⟨heq, hpos, hltv⟩
      · exact hlt
    have hv_lt : |v| < R := by
      rcases eq_or_lt_of_le hv_le with heq | hlt
      · exfalso
        have hu0 : u = 0 ∨ 0 < |u| := by omega
        rcases hu0 with hu0_eq | hpos
        · exact hse2 ⟨hu0_eq, heq⟩
        · exact hce2 ⟨hpos, hu_lt, heq⟩
      · exact hlt
    have huv_ne : |u| ≠ |v| := by
      intro heq
      have hu_pos : 0 < |u| := by
        by_contra hle
        have hua : |u| = 0 := by omega
        have hva : |v| = 0 := hua ▸ heq.symm
        exact hfc ⟨hu_zero.mp hua, hv_zero.mp hva⟩
      exact hcc ⟨hu_pos, hu_lt, heq⟩
    centerEdgeOfSticker s hu_lt hv_lt huv_ne

theorem stickerToOrbit_of_corner {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (h : |Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentV| = (n : ℤ) - 1) :
    stickerToOrbit hn s =
      .corner (CornerPos.ofVec s.pos, (CornerPos.ofVec s.pos).orientOfAxis s.norm.axis) := by
  dsimp only [stickerToOrbit]
  rw [dite_eq_left h]

theorem stickerToOrbit_of_singleEdge1 {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (hodd : Odd n)
    (h : |Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      Face.dot s.pos s.norm.tangentV = 0) :
    let e := SingleEdgePos.ofVec
      (Face.ofFrame s.norm (signOfBool (boolOfSign (Face.dot s.pos s.norm.tangentU))) 0 1)
    stickerToOrbit hn s = .singleEdge hodd (e, e.orientOfAxis s.norm.axis) := by
  have hnc : ¬(|Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentV| = (n : ℤ) - 1) := by
    intro h0; have := h0.2; rw [h.2, abs_zero] at this; omega
  dsimp only [stickerToOrbit]
  rw [dite_eq_right hnc, dite_eq_left h]

theorem stickerToOrbit_of_singleEdge2 {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (hodd : Odd n)
    (h : Face.dot s.pos s.norm.tangentU = 0 ∧
      |Face.dot s.pos s.norm.tangentV| = (n : ℤ) - 1) :
    let e := SingleEdgePos.ofVec
      (Face.ofFrame s.norm 0 (signOfBool (boolOfSign (Face.dot s.pos s.norm.tangentV))) 1)
    stickerToOrbit hn s = .singleEdge hodd (e, e.orientOfAxis s.norm.axis) := by
  have hnc : ¬(|Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentV| = (n : ℤ) - 1) := by
    intro h0; have := h0.1; rw [h.1, abs_zero] at this; omega
  have hns1 : ¬(|Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      Face.dot s.pos s.norm.tangentV = 0) := by
    intro h0; have := h0.1; rw [h.1, abs_zero] at this; omega
  dsimp only [stickerToOrbit]
  rw [dite_eq_right hnc, dite_eq_right hns1, dite_eq_left h]

theorem stickerToOrbit_of_coupledEdge1 {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (h : |Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      0 < |Face.dot s.pos s.norm.tangentV| ∧
      |Face.dot s.pos s.norm.tangentV| < (n : ℤ) - 1) :
    let i := coupledSliceOfDist (mem_gridCoord_abs (mem_gridCoord_of_dot_tangentV s)) h.2.1 h.2.2
    let e := CoupledEdgePos.ofVecs
      (Face.ofFrame s.norm (signOfBool (boolOfSign (Face.dot s.pos s.norm.tangentU))) 0 1)
      (Face.ofFrame s.norm 0 (signOfBool (boolOfSign (Face.dot s.pos s.norm.tangentV))) 0)
    stickerToOrbit hn s = .coupledEdge i (e, e.orientOfAxis s.norm.axis) := by
  have hnc : ¬(|Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentV| = (n : ℤ) - 1) := by intro h0; omega
  have hns1 : ¬(|Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      Face.dot s.pos s.norm.tangentV = 0) := by
    intro h0; have := h.2.1; rw [h0.2, abs_zero] at this; omega
  have hns2 : ¬(Face.dot s.pos s.norm.tangentU = 0 ∧
      |Face.dot s.pos s.norm.tangentV| = (n : ℤ) - 1) := by intro h0; omega
  dsimp only [stickerToOrbit]
  rw [dite_eq_right hnc, dite_eq_right hns1, dite_eq_right hns2, dite_eq_left h]

theorem stickerToOrbit_of_coupledEdge2 {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (h : 0 < |Face.dot s.pos s.norm.tangentU| ∧
      |Face.dot s.pos s.norm.tangentU| < (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentV| = (n : ℤ) - 1) :
    let i := coupledSliceOfDist (mem_gridCoord_abs (mem_gridCoord_of_dot_tangentU s)) h.1 h.2.1
    let e := CoupledEdgePos.ofVecs
      (Face.ofFrame s.norm 0 (signOfBool (boolOfSign (Face.dot s.pos s.norm.tangentV))) 1)
      (Face.ofFrame s.norm (signOfBool (boolOfSign (Face.dot s.pos s.norm.tangentU))) 0 0)
    stickerToOrbit hn s = .coupledEdge i (e, e.orientOfAxis s.norm.axis) := by
  have hnc : ¬(|Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentV| = (n : ℤ) - 1) := by intro h0; omega
  have hns1 : ¬(|Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      Face.dot s.pos s.norm.tangentV = 0) := by intro h0; omega
  have hns2 : ¬(Face.dot s.pos s.norm.tangentU = 0 ∧
      |Face.dot s.pos s.norm.tangentV| = (n : ℤ) - 1) := by
    intro h0; have := h.1; rw [h0.1, abs_zero] at this; omega
  have hnce1 : ¬(|Face.dot s.pos s.norm.tangentU| = (n : ℤ) - 1 ∧
      0 < |Face.dot s.pos s.norm.tangentV| ∧
      |Face.dot s.pos s.norm.tangentV| < (n : ℤ) - 1) := by intro h0; omega
  dsimp only [stickerToOrbit]
  rw [dite_eq_right hnc, dite_eq_right hns1, dite_eq_right hns2, dite_eq_right hnce1,
    dite_eq_left h]

theorem stickerToOrbit_of_fixedCenter {n : ℕ} (hn : 2 ≤ n) (s : Sticker n) (hodd : Odd n)
    (h : Face.dot s.pos s.norm.tangentU = 0 ∧ Face.dot s.pos s.norm.tangentV = 0) :
    stickerToOrbit hn s = .fixedCenter hodd s.norm := by
  have hu0 : |Face.dot s.pos s.norm.tangentU| = 0 := by rw [h.1, abs_zero]
  have hv0 : |Face.dot s.pos s.norm.tangentV| = 0 := by rw [h.2, abs_zero]
  dsimp only [stickerToOrbit]
  rw [dite_eq_right (by intro h0; omega), dite_eq_right (by intro h0; omega),
    dite_eq_right (by intro h0; omega), dite_eq_right (by intro h0; omega),
    dite_eq_right (by intro h0; omega), dite_eq_left h]

theorem stickerToOrbit_of_centerCorner {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (h : 0 < |Face.dot s.pos s.norm.tangentU| ∧
      |Face.dot s.pos s.norm.tangentU| < (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentU| = |Face.dot s.pos s.norm.tangentV|) :
    let i := coupledSliceOfDist (mem_gridCoord_abs (mem_gridCoord_of_dot_tangentU s)) h.1 h.2.1
    stickerToOrbit hn s =
      .centerCorner i (s.norm, centerCornerQuadOfSigns
        (Face.dot s.pos s.norm.tangentU) (Face.dot s.pos s.norm.tangentV)) := by
  have hnfc : ¬(Face.dot s.pos s.norm.tangentU = 0 ∧ Face.dot s.pos s.norm.tangentV = 0) := by
    intro h0; have := h.1; rw [h0.1, abs_zero] at this; omega
  dsimp only [stickerToOrbit]
  rw [dite_eq_right (by intro h0; omega), dite_eq_right (by intro h0; omega),
    dite_eq_right (by intro h0; omega), dite_eq_right (by intro h0; omega),
    dite_eq_right (by intro h0; omega), dite_eq_right hnfc, dite_eq_left h]

private lemma stickerToOrbit_eq_centerEdgeOfSticker {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (h1 : |Face.dot s.pos s.norm.tangentU| < (n : ℤ) - 1)
    (h2 : |Face.dot s.pos s.norm.tangentV| < (n : ℤ) - 1)
    (h3 : |Face.dot s.pos s.norm.tangentU| ≠ |Face.dot s.pos s.norm.tangentV|) :
    stickerToOrbit hn s = centerEdgeOfSticker s h1 h2 h3 := by
  have hnfc : ¬(Face.dot s.pos s.norm.tangentU = 0 ∧ Face.dot s.pos s.norm.tangentV = 0) := by
    intro h0; exact h3 (by rw [h0.1, h0.2, abs_zero])
  dsimp only [stickerToOrbit]
  rw [dite_eq_right (by intro h0; omega), dite_eq_right (by intro h0; omega),
    dite_eq_right (by intro h0; omega), dite_eq_right (by intro h0; omega),
    dite_eq_right (by intro h0; omega), dite_eq_right hnfc,
    dite_eq_right (by intro h0; exact h3 h0.2.2)]

theorem stickerToOrbit_of_centerEdge0 {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (h : |Face.dot s.pos s.norm.tangentU| < (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentV| < (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentU| ≠ |Face.dot s.pos s.norm.tangentV| ∧
      0 < Face.dot s.pos s.norm.tangentU ∧ 0 ≤ Face.dot s.pos s.norm.tangentV) :
    have hu_lt : Face.dot s.pos s.norm.tangentU < (n : ℤ) - 1 := by
      have := abs_of_pos h.2.2.2.1; omega
    have hv_lt : Face.dot s.pos s.norm.tangentV < (n : ℤ) - 1 := by
      have := abs_of_nonneg h.2.2.2.2; omega
    let i := coupledSliceOfDist (mem_gridCoord_of_dot_tangentU s) h.2.2.2.1 hu_lt
    let j := centerSliceOfDist (mem_gridCoord_of_dot_tangentV s) h.2.2.2.2 hv_lt
    have hij : i.1.1 ≠ j.1.1 := fun heq ↦ h.2.2.1 (by
      have hi_eq := orbitDist_coupledSliceOfDist (mem_gridCoord_of_dot_tangentU s) h.2.2.2.1 hu_lt
      have hj_eq := orbitDist_centerSliceOfDist (mem_gridCoord_of_dot_tangentV s) h.2.2.2.2 hv_lt
      calc |Face.dot s.pos s.norm.tangentU|
          = Face.dot s.pos s.norm.tangentU := abs_of_pos h.2.2.2.1
        _ = orbitDist n i.1.1 := hi_eq.symm
        _ = orbitDist n j.1.1 := congrArg (orbitDist n) heq
        _ = Face.dot s.pos s.norm.tangentV := hj_eq
        _ = |Face.dot s.pos s.norm.tangentV| := (abs_of_nonneg h.2.2.2.2).symm)
    stickerToOrbit hn s = .centerEdge ⟨(i, j), hij⟩ (s.norm, 0) := by
  rw [stickerToOrbit_eq_centerEdgeOfSticker hn s h.1 h.2.1 h.2.2.1]
  dsimp only [centerEdgeOfSticker]; rw [dite_eq_left ⟨h.2.2.2.1, h.2.2.2.2⟩]

theorem stickerToOrbit_of_centerEdge1 {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (h : |Face.dot s.pos s.norm.tangentU| < (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentV| < (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentU| ≠ |Face.dot s.pos s.norm.tangentV| ∧
      0 ≤ Face.dot s.pos s.norm.tangentU ∧ Face.dot s.pos s.norm.tangentV < 0) :
    have hnv_pos : 0 < -Face.dot s.pos s.norm.tangentV := by omega
    have hnv_lt : -Face.dot s.pos s.norm.tangentV < (n : ℤ) - 1 := by
      have := abs_of_neg h.2.2.2.2; omega
    have hu_lt : Face.dot s.pos s.norm.tangentU < (n : ℤ) - 1 := by
      have := abs_of_nonneg h.2.2.2.1; omega
    let i := coupledSliceOfDist (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentV s))
      hnv_pos hnv_lt
    let j := centerSliceOfDist (mem_gridCoord_of_dot_tangentU s) h.2.2.2.1 hu_lt
    have hij : i.1.1 ≠ j.1.1 := fun heq ↦ h.2.2.1.symm (by
      have hi_eq := orbitDist_coupledSliceOfDist
        (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentV s)) hnv_pos hnv_lt
      have hj_eq := orbitDist_centerSliceOfDist (mem_gridCoord_of_dot_tangentU s) h.2.2.2.1 hu_lt
      calc |Face.dot s.pos s.norm.tangentV|
          = -Face.dot s.pos s.norm.tangentV := abs_of_neg h.2.2.2.2
        _ = orbitDist n i.1.1 := hi_eq.symm
        _ = orbitDist n j.1.1 := congrArg (orbitDist n) heq
        _ = Face.dot s.pos s.norm.tangentU := hj_eq
        _ = |Face.dot s.pos s.norm.tangentU| := (abs_of_nonneg h.2.2.2.1).symm)
    stickerToOrbit hn s = .centerEdge ⟨(i, j), hij⟩ (s.norm, 1) := by
  rw [stickerToOrbit_eq_centerEdgeOfSticker hn s h.1 h.2.1 h.2.2.1]
  dsimp only [centerEdgeOfSticker]
  rw [dite_eq_right (by intro h0; omega), dite_eq_left ⟨h.2.2.2.1, h.2.2.2.2⟩]

theorem stickerToOrbit_of_centerEdge2 {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (h : |Face.dot s.pos s.norm.tangentU| < (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentV| < (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentU| ≠ |Face.dot s.pos s.norm.tangentV| ∧
      Face.dot s.pos s.norm.tangentU < 0 ∧ Face.dot s.pos s.norm.tangentV ≤ 0) :
    have hnu_pos : 0 < -Face.dot s.pos s.norm.tangentU := by omega
    have hnv_nn : 0 ≤ -Face.dot s.pos s.norm.tangentV := by omega
    have hnu_lt : -Face.dot s.pos s.norm.tangentU < (n : ℤ) - 1 := by
      have := abs_of_neg h.2.2.2.1; omega
    have hnv_lt : -Face.dot s.pos s.norm.tangentV < (n : ℤ) - 1 := by
      have := abs_of_nonpos h.2.2.2.2; omega
    let i := coupledSliceOfDist (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentU s))
      hnu_pos hnu_lt
    let j := centerSliceOfDist (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentV s))
      hnv_nn hnv_lt
    have hij : i.1.1 ≠ j.1.1 := fun heq ↦ h.2.2.1 (by
      have hi_eq := orbitDist_coupledSliceOfDist
        (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentU s)) hnu_pos hnu_lt
      have hj_eq := orbitDist_centerSliceOfDist
        (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentV s)) hnv_nn hnv_lt
      calc |Face.dot s.pos s.norm.tangentU|
          = -Face.dot s.pos s.norm.tangentU := abs_of_neg h.2.2.2.1
        _ = orbitDist n i.1.1 := hi_eq.symm
        _ = orbitDist n j.1.1 := congrArg (orbitDist n) heq
        _ = -Face.dot s.pos s.norm.tangentV := hj_eq
        _ = |Face.dot s.pos s.norm.tangentV| := (abs_of_nonpos h.2.2.2.2).symm)
    stickerToOrbit hn s = .centerEdge ⟨(i, j), hij⟩ (s.norm, 2) := by
  rw [stickerToOrbit_eq_centerEdgeOfSticker hn s h.1 h.2.1 h.2.2.1]
  dsimp only [centerEdgeOfSticker]
  rw [dite_eq_right (by intro h0; omega), dite_eq_right (by intro h0; omega),
    dite_eq_left ⟨h.2.2.2.1, h.2.2.2.2⟩]

theorem stickerToOrbit_of_centerEdge3 {n : ℕ} (hn : 2 ≤ n) (s : Sticker n)
    (h : |Face.dot s.pos s.norm.tangentU| < (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentV| < (n : ℤ) - 1 ∧
      |Face.dot s.pos s.norm.tangentU| ≠ |Face.dot s.pos s.norm.tangentV| ∧
      Face.dot s.pos s.norm.tangentU ≤ 0 ∧ 0 < Face.dot s.pos s.norm.tangentV) :
    have hv_lt : Face.dot s.pos s.norm.tangentV < (n : ℤ) - 1 := by
      have := abs_of_pos h.2.2.2.2; omega
    have hnu_nn : 0 ≤ -Face.dot s.pos s.norm.tangentU := by omega
    have hnu_lt : -Face.dot s.pos s.norm.tangentU < (n : ℤ) - 1 := by
      have := abs_of_nonpos h.2.2.2.1; omega
    let i := coupledSliceOfDist (mem_gridCoord_of_dot_tangentV s) h.2.2.2.2 hv_lt
    let j := centerSliceOfDist (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentU s))
      hnu_nn hnu_lt
    have hij : i.1.1 ≠ j.1.1 := fun heq ↦ h.2.2.1.symm (by
      have hi_eq := orbitDist_coupledSliceOfDist (mem_gridCoord_of_dot_tangentV s) h.2.2.2.2 hv_lt
      have hj_eq := orbitDist_centerSliceOfDist
        (mem_gridCoord_neg (mem_gridCoord_of_dot_tangentU s)) hnu_nn hnu_lt
      calc |Face.dot s.pos s.norm.tangentV|
          = Face.dot s.pos s.norm.tangentV := abs_of_pos h.2.2.2.2
        _ = orbitDist n i.1.1 := hi_eq.symm
        _ = orbitDist n j.1.1 := congrArg (orbitDist n) heq
        _ = -Face.dot s.pos s.norm.tangentU := hj_eq
        _ = |Face.dot s.pos s.norm.tangentU| := (abs_of_nonpos h.2.2.2.1).symm)
    stickerToOrbit hn s = .centerEdge ⟨(i, j), hij⟩ (s.norm, 3) := by
  rw [stickerToOrbit_eq_centerEdgeOfSticker hn s h.1 h.2.1 h.2.2.1]
  dsimp only [centerEdgeOfSticker]
  rw [dite_eq_right (by intro h0; omega), dite_eq_right (by intro h0; omega),
    dite_eq_right (by intro h0; omega)]

/-- Exhaustive 11-way geometric trichotomy for the tangential coordinates `(u, v)` of a sticker. -/
theorem sticker_uv_cases {n : ℕ} (hn : 2 ≤ n) (s : Sticker n) :
    let R : ℤ := (n : ℤ) - 1
    let u := Face.dot s.pos s.norm.tangentU
    let v := Face.dot s.pos s.norm.tangentV
    (|u| = R ∧ |v| = R) ∨
    (|u| = R ∧ v = 0) ∨
    (u = 0 ∧ |v| = R) ∨
    (|u| = R ∧ 0 < |v| ∧ |v| < R) ∨
    (0 < |u| ∧ |u| < R ∧ |v| = R) ∨
    (u = 0 ∧ v = 0) ∨
    (0 < |u| ∧ |u| < R ∧ |u| = |v|) ∨
    (|u| < R ∧ |v| < R ∧ |u| ≠ |v| ∧
      ((0 < u ∧ 0 ≤ v) ∨ (0 ≤ u ∧ v < 0) ∨ (u < 0 ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 < v))) := by
  let R : ℤ := (n : ℤ) - 1
  let u := Face.dot s.pos s.norm.tangentU
  let v := Face.dot s.pos s.norm.tangentV
  have hR : 0 < R := by dsimp only [R]; omega
  have hu_le : |u| ≤ R := abs_dot_tangentU_le s
  have hv_le : |v| ≤ R := abs_dot_tangentV_le s
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hv0 : 0 ≤ |v| := abs_nonneg v
  have haz_u : |u| = 0 ↔ u = 0 := abs_eq_zero
  have haz_v : |v| = 0 ↔ v = 0 := abs_eq_zero
  rcases eq_or_lt_of_le hu_le with huR | hult
  · rcases eq_or_lt_of_le hv_le with hvR | hvlt
    · exact Or.inl ⟨huR, hvR⟩
    · by_cases hvz : v = 0
      · exact Or.inr (Or.inl ⟨huR, hvz⟩)
      · have hvp : 0 < |v| := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨huR, hvp, hvlt⟩)))
  · rcases eq_or_lt_of_le hv_le with hvR | hvlt
    · by_cases huz : u = 0
      · exact Or.inr (Or.inr (Or.inl ⟨huz, hvR⟩))
      · have hup : 0 < |u| := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hup, hult, hvR⟩))))
    · by_cases huv : |u| = |v|
      · by_cases huz : u = 0
        · have hva : |v| = 0 := by rw [← huv, huz, abs_zero]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨huz, haz_v.mp hva⟩)))))
        · have hup : 0 < |u| := by omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hup, hult, huv⟩))))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hult, hvlt, huv, ?_⟩))))))
        omega

end RubiksCube

end Papers.arxiv_2112_08602
