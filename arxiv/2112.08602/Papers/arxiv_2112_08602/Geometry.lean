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

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Order.AbsoluteValue.Int
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Tactic.FinCases

/-!
# Three-Dimensional Geometry, Slice Moves, and Group Actions of the Rubik's Cube

This module defines the canonical 3D geometric carrier `RubiksCube.Sticker n` of the $6 n^2$
stickers of an $n \times n \times n$ Rubik's Cube, slice rotations `RubiksCube.sliceTurn`,
whole-cube rotations `RubiksCube.wholeRot`, the move homomorphism `RubiksCube.sliceTurnHom` from
the free group on slice moves into `Equiv.Perm (RubiksCube.Sticker n)`, the Rubik's Cube symmetry
group `RubiksCube.CubeGroup n`, the coloring action `RubiksCube.CubeColoring n` and space of
physically distinct valid configurations `RubiksCube.PhysConfig n`, and the invariant cubie-orbit
index types for corners, single edges, coupled edges, center corners, center edges, and fixed
centers.

## Main declarations

- `RubiksCube.Axis`, `RubiksCube.Face`: coordinate axes and the six cube faces with right-handed
  tangent frames `(tangentU f, tangentV f, normalVec f)`.
- `RubiksCube.Sticker`, `RubiksCube.Sticker.equivFaceFin`, `RubiksCube.Sticker.card_sticker`:
  the $6 n^2$ stickers embedded in $\mathbb{Z}^3 \times \mathrm{Face}$.
- `RubiksCube.sliceTurn`, `RubiksCube.wholeRot`, `RubiksCube.faceTurn`,
  `RubiksCube.sliceTurnHom`, `RubiksCube.CubeGroup`: slice rotations, move homomorphism, and the
  Rubik's Cube symmetry group $\mathbf{G}_n \le S_{6n^2}$.
- `RubiksCube.CubeColoring`, `RubiksCube.solvedColoring`, `RubiksCube.PhysConfig`: physical
  colorings and the orbit $\mathcal{S}_{\mathrm{phys}}(n)$ of reachable distinct states.
- `RubiksCube.CoupledSliceIdx`, `RubiksCube.CenterSliceIdx`, `RubiksCube.CenterEdgeOrbitIdx`:
  orbit index types and exact parity-dependent orbit counts.

## Source correspondence

Corresponds to Section 2 of `arXiv:2112.08602` (v1, 2021-12-15):
- Cubie coordinates, move notation, $\varphi : \mathbf{M}_n \to \mathbf{S}_{6n^2}$,
  $\mathbf{G} := \varphi(\mathbf{M}_n)$, and $\mathcal{S}_{\mathrm{phys}}$.

## Formalization Notes

None in this foundational geometry module.
-/

@[expose] public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Axes, Faces, and 90-Degree Rotations -/

/-- The three coordinate axes of the ambient three-dimensional cube lattice. -/
inductive Axis : Type
  | x
  | y
  | z
  deriving DecidableEq, Repr

namespace Axis

/-- Canonical equivalence between `RubiksCube.Axis` and `Fin 3`. -/
def toFin : Axis ≃ Fin 3 where
  toFun
    | .x => 0
    | .y => 1
    | .z => 2
  invFun i := match i with
    | ⟨0, _⟩ => .x
    | ⟨1, _⟩ => .y
    | ⟨2, _⟩ => .z
  left_inv a := by
    cases a
    all_goals rfl
  right_inv i := by
    fin_cases i
    all_goals rfl

instance instFintype : Fintype Axis :=
  Fintype.ofEquiv (Fin 3) toFin.symm

@[simp, grind =]
theorem card_axis : Fintype.card Axis = 3 := by
  rw [Fintype.card_congr toFin, Fintype.card_fin]

/-- Cyclic successor of a coordinate axis `x ↦ y ↦ z ↦ x`. -/
def next : Axis → Axis
  | .x => .y
  | .y => .z
  | .z => .x

/-- Cyclic predecessor of a coordinate axis `x ↦ z ↦ y ↦ x`. -/
def prev : Axis → Axis
  | .x => .z
  | .y => .x
  | .z => .y

@[simp, grind =]
theorem next_prev (a : Axis) : a.prev.next = a := by
  cases a
  all_goals rfl

@[simp, grind =]
theorem prev_next (a : Axis) : a.next.prev = a := by
  cases a
  all_goals rfl

end Axis

/-- The six faces of the Rubik's Cube: Front, Back, Right, Left, Up, Down. -/
inductive Face : Type
  | F
  | B
  | R
  | L
  | U
  | D
  deriving DecidableEq, Repr

namespace Face

/-- Equivalence identifying `RubiksCube.Face` with `Axis × Bool`. -/
def toAxisBool : Face ≃ Axis × Bool where
  toFun
    | .F => (.z, true)
    | .B => (.z, false)
    | .R => (.x, true)
    | .L => (.x, false)
    | .U => (.y, true)
    | .D => (.y, false)
  invFun p := match p with
    | (.z, true) => .F
    | (.z, false) => .B
    | (.x, true) => .R
    | (.x, false) => .L
    | (.y, true) => .U
    | (.y, false) => .D
  left_inv f := by
    cases f
    all_goals rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    cases a
    all_goals cases b
    all_goals rfl

instance instFintype : Fintype Face :=
  Fintype.ofEquiv (Axis × Bool) toAxisBool.symm

@[simp, grind =]
theorem card_face : Fintype.card Face = 6 := by
  rw [Fintype.card_congr toAxisBool, Fintype.card_prod, Axis.card_axis, Fintype.card_bool]

/-- The coordinate axis perpendicular to face `f`. -/
def axis : Face → Axis
  | .F | .B => .z
  | .R | .L => .x
  | .U | .D => .y

/-- The outward unit sign (`+1` or `-1`) of face `f` along `f.axis`. -/
def sign : Face → ℤ
  | .F | .R | .U => 1
  | .B | .L | .D => -1

/-- The opposite face of `f`. -/
def opp : Face → Face
  | .F => .B
  | .B => .F
  | .R => .L
  | .L => .R
  | .U => .D
  | .D => .U

@[simp, grind =]
theorem opp_opp (f : Face) : f.opp.opp = f := by
  cases f
  all_goals rfl

@[simp, grind =]
theorem axis_opp (f : Face) : f.opp.axis = f.axis := by
  cases f
  all_goals rfl

@[simp, grind =]
theorem sign_opp (f : Face) : f.opp.sign = -f.sign := by
  cases f
  all_goals rfl

@[simp]
theorem sign_sq (f : Face) : f.sign * f.sign = 1 := by
  cases f
  all_goals decide

@[simp]
theorem sign_abs (f : Face) : |f.sign| = 1 := by
  cases f
  all_goals decide

theorem sign_ne_zero (f : Face) : f.sign ≠ 0 := by
  cases f
  all_goals decide

theorem sign_eq_one_or_neg_one (f : Face) : f.sign = 1 ∨ f.sign = -1 := by
  cases f
  all_goals decide

/-- Outward unit normal vector of face `f` in `Axis → ℤ`. -/
def normalVec (f : Face) (a : Axis) : ℤ :=
  if a = f.axis then f.sign else 0

theorem normalVec_def (f : Face) (a : Axis) :
    f.normalVec a = if a = f.axis then f.sign else 0 := rfl

/-- First tangent unit vector `U` of the right-handed face frame `(U, V, N)`. -/
def tangentU (f : Face) (a : Axis) : ℤ :=
  match f, a with
  | .F, .x => 1 | .B, .x => -1 | .R, .z => -1 | .L, .z => 1 | .U, .x => 1 | .D, .x => 1
  | _, _ => 0

/-- Second tangent unit vector `V` of the right-handed face frame `(U, V, N)`. -/
def tangentV (f : Face) (a : Axis) : ℤ :=
  match f, a with
  | .F, .y => 1 | .B, .y => 1 | .R, .y => 1 | .L, .y => 1 | .U, .z => -1 | .D, .z => 1
  | _, _ => 0

/-- Axis index of `tangentU f`. -/
def axisU : Face → Axis
  | .F | .B | .U | .D => .x
  | .R | .L => .z

/-- Axis index of `tangentV f`. -/
def axisV : Face → Axis
  | .F | .B | .R | .L => .y
  | .U | .D => .z

/-- Sign of `tangentU f` along `axisU f`. -/
def signU : Face → ℤ
  | .F | .L | .U | .D => 1
  | .B | .R => -1

/-- Sign of `tangentV f` along `axisV f`. -/
def signV : Face → ℤ
  | .F | .B | .R | .L | .D => 1
  | .U => -1

theorem frame_pairwise_ne (f : Face) :
    f.axisU ≠ f.axisV ∧ f.axisU ≠ f.axis ∧ f.axisV ≠ f.axis := by
  cases f
  all_goals decide

theorem axis_cases (f : Face) (a : Axis) :
    a = f.axis ∨ a = f.axisU ∨ a = f.axisV := by
  cases f
  all_goals cases a
  all_goals decide

/-- Dot product of two integer vectors in `Axis → ℤ`. -/
def dot (u v : Axis → ℤ) : ℤ :=
  u .x * v .x + u .y * v .y + u .z * v .z

theorem dot_tangentU (f : Face) (v : Axis → ℤ) :
    dot v f.tangentU = f.signU * v f.axisU := by
  cases f
  all_goals simp [dot, tangentU, signU, axisU]

theorem dot_tangentV (f : Face) (v : Axis → ℤ) :
    dot v f.tangentV = f.signV * v f.axisV := by
  cases f
  all_goals simp [dot, tangentV, signV, axisV]

theorem dot_normalVec (f : Face) (v : Axis → ℤ) :
    dot v f.normalVec = f.sign * v f.axis := by
  cases f
  all_goals simp [dot, normalVec, sign, axis]

/-- Reconstructs a vector in `Axis → ℤ` from its components in the face frame `(U, V, N)`. -/
def ofFrame (f : Face) (u v w : ℤ) (a : Axis) : ℤ :=
  u * f.tangentU a + v * f.tangentV a + w * f.normalVec a

theorem ofFrame_axis (f : Face) (u v w : ℤ) :
    ofFrame f u v w f.axis = w * f.sign := by
  cases f
  all_goals simp [ofFrame, tangentU, tangentV, normalVec, axis, sign]

theorem ofFrame_axisU (f : Face) (u v w : ℤ) :
    ofFrame f u v w f.axisU = u * f.signU := by
  cases f
  all_goals simp [ofFrame, tangentU, tangentV, normalVec, axisU, axis, signU]

theorem ofFrame_axisV (f : Face) (u v w : ℤ) :
    ofFrame f u v w f.axisV = v * f.signV := by
  cases f
  all_goals simp [ofFrame, tangentU, tangentV, normalVec, axisV, axis, signV]

theorem dot_tangentU_ofFrame (f : Face) (u v w : ℤ) :
    dot (ofFrame f u v w) f.tangentU = u := by
  cases f
  all_goals simp [dot, ofFrame, tangentU, tangentV, normalVec, axis, sign]

theorem dot_tangentV_ofFrame (f : Face) (u v w : ℤ) :
    dot (ofFrame f u v w) f.tangentV = v := by
  cases f
  all_goals simp [dot, ofFrame, tangentU, tangentV, normalVec, axis, sign]

theorem ofFrame_dot (f : Face) (p : Axis → ℤ) :
    ofFrame f (dot p f.tangentU) (dot p f.tangentV) (dot p f.normalVec) = p := by
  funext a
  cases f
  all_goals cases a
  all_goals simp [ofFrame, dot, tangentU, tangentV, normalVec, axis, sign]

end Face

/-- Clockwise 90-degree rotation of `v : Axis → ℤ` when viewed from outside face `f`. -/
def rotVec (f : Face) (v : Axis → ℤ) : Axis → ℤ
  | a => match f, a with
    | .R, .x => v .x | .R, .y => v .z | .R, .z => -v .y
    | .L, .x => v .x | .L, .y => -v .z | .L, .z => v .y
    | .U, .x => -v .z | .U, .y => v .y | .U, .z => v .x
    | .D, .x => v .z | .D, .y => v .y | .D, .z => -v .x
    | .F, .x => v .y | .F, .y => -v .x | .F, .z => v .z
    | .B, .x => -v .y | .B, .y => v .x | .B, .z => v .z

/-- Clockwise 90-degree rotation on `Face` corresponding to `rotVec f`. -/
def rotFace (f g : Face) : Face :=
  match f, g with
  | .R, .R => .R | .R, .L => .L | .R, .U => .B | .R, .B => .D | .R, .D => .F | .R, .F => .U
  | .L, .R => .R | .L, .L => .L | .L, .U => .F | .L, .F => .D | .L, .D => .B | .L, .B => .U
  | .U, .U => .U | .U, .D => .D | .U, .F => .L | .U, .L => .B | .U, .B => .R | .U, .R => .F
  | .D, .U => .U | .D, .D => .D | .D, .F => .R | .D, .R => .B | .D, .B => .L | .D, .L => .F
  | .F, .F => .F | .F, .B => .B | .F, .U => .R | .F, .R => .D | .F, .D => .L | .F, .L => .U
  | .B, .F => .F | .B, .B => .B | .B, .U => .L | .B, .L => .D | .B, .D => .R | .B, .R => .U

@[simp, grind =]
theorem rotVec_axis (f : Face) (v : Axis → ℤ) : rotVec f v f.axis = v f.axis := by
  cases f
  all_goals rfl

@[simp, grind =]
theorem rotVec_opp (f : Face) (v : Axis → ℤ) : rotVec f (rotVec f.opp v) = v := by
  funext a
  cases f
  all_goals cases a
  all_goals simp [rotVec, Face.opp]

@[simp, grind =]
theorem rotVec_opp' (f : Face) (v : Axis → ℤ) : rotVec f.opp (rotVec f v) = v := by
  funext a
  cases f
  all_goals cases a
  all_goals simp [rotVec, Face.opp]

theorem rotVec_pow_four (f : Face) (v : Axis → ℤ) : (rotVec f)^[4] v = v := by
  funext a
  cases f
  all_goals cases a
  all_goals simp [rotVec]

theorem rotVec_normalVec (f g : Face) :
    rotVec f g.normalVec = (rotFace f g).normalVec := by
  funext a
  cases f
  all_goals cases g
  all_goals cases a
  all_goals rfl

@[simp, grind =]
theorem rotFace_opp (f g : Face) : rotFace f (rotFace f.opp g) = g := by
  cases f
  all_goals cases g
  all_goals rfl

@[simp, grind =]
theorem rotFace_opp' (f g : Face) : rotFace f.opp (rotFace f g) = g := by
  cases f
  all_goals cases g
  all_goals rfl

theorem rotFace_pow_four (f g : Face) : (rotFace f)^[4] g = g := by
  cases f
  all_goals cases g
  all_goals rfl

@[simp, grind =]
theorem rotFace_self (f : Face) : rotFace f f = f := by
  cases f
  all_goals rfl

theorem rotVec_neg_mem_range (v : Axis → ℤ) (a : Axis) (n : ℕ)
    (h : ∃ k : Fin n, v a = 2 * (k : ℤ) - ((n : ℤ) - 1)) :
    ∃ k' : Fin n, -v a = 2 * (k' : ℤ) - ((n : ℤ) - 1) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨⟨n - 1 - k.1, by omega⟩, ?_⟩
  have h1 : (k.1 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have h2 : ((n - 1 - k.1 : ℕ) : ℤ) = (n : ℤ) - 1 - (k : ℤ) := by omega
  rw [hk, h2]
  ring

theorem rotVec_coord_mem (f : Face) (v : Axis → ℤ) (n : ℕ)
    (hv : ∀ a : Axis, ∃ k : Fin n, v a = 2 * (k : ℤ) - ((n : ℤ) - 1)) :
    ∀ a : Axis, ∃ k : Fin n, rotVec f v a = 2 * (k : ℤ) - ((n : ℤ) - 1) := by
  intro a
  cases f
  all_goals cases a
  all_goals first | exact hv _ | exact rotVec_neg_mem_range v _ n (hv _)

theorem rotVec_on_face (f : Face) (v : Axis → ℤ) (g : Face) (n : ℕ)
    (hg : v g.axis = g.sign * ((n : ℤ) - 1)) :
    rotVec f v (rotFace f g).axis = (rotFace f g).sign * ((n : ℤ) - 1) := by
  cases f
  all_goals cases g
  all_goals simp_all [rotVec, rotFace, Face.axis, Face.sign]

/-! ### Geometric Lattice Coordinates and the $6n^2$ Stickers -/

/-- Centered integer lattice coordinate `2k - (n - 1)` for `k : Fin n`. -/
def gridCoord (n : ℕ) (k : Fin n) : ℤ :=
  2 * (k : ℤ) - ((n : ℤ) - 1)

theorem gridCoord_def (n : ℕ) (k : Fin n) :
    gridCoord n k = 2 * (k : ℤ) - ((n : ℤ) - 1) := rfl

theorem gridCoord_injective (n : ℕ) : Function.Injective (gridCoord n) := by
  intro a b h
  have hval : a.1 = b.1 := by
    rw [gridCoord_def, gridCoord_def] at h
    omega
  exact Fin.ext hval

theorem gridCoord_rev (n : ℕ) (k : Fin n) :
    gridCoord n ⟨n - 1 - k.1, by omega⟩ = -gridCoord n k := by
  have hk : (k.1 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have h1 : ((n - 1 - k.1 : ℕ) : ℤ) = (n : ℤ) - 1 - (k : ℤ) := by omega
  simp only [gridCoord_def, h1]
  ring

theorem gridCoord_abs_le (n : ℕ) (k : Fin n) : |gridCoord n k| ≤ (n : ℤ) - 1 := by
  rw [gridCoord_def, abs_le]
  omega

/-- A sticker on the $n \times n \times n$ Rubik's Cube, represented by its 3D cubie lattice
coordinates `pos : Axis → ℤ` and outward face normal `norm : Face`. -/
@[ext]
structure Sticker (n : ℕ) where
  /-- Lattice position of the cubie carrying this sticker. -/
  pos : Axis → ℤ
  /-- Outward face normal of this sticker. -/
  norm : Face
  /-- Each coordinate lies in the $n$-point lattice `gridCoord n`. -/
  coord_mem : ∀ a : Axis, ∃ k : Fin n, pos a = gridCoord n k
  /-- The sticker lies on the outer boundary face `norm`. -/
  on_face : pos norm.axis = norm.sign * ((n : ℤ) - 1)

namespace Sticker

/-- Lattice index `Fin n` recovered from a centered coordinate `x = gridCoord n k`. -/
def coordIdx {n : ℕ} (x : ℤ) (hx : ∃ k : Fin n, x = gridCoord n k) : Fin n :=
  ⟨((x + ((n : ℤ) - 1)) / 2).toNat, by
    obtain ⟨k, rfl⟩ := hx
    rw [gridCoord_def]
    have hlt : k.1 < n := k.2
    omega⟩

theorem gridCoord_coordIdx {n : ℕ} {x : ℤ} (hx : ∃ k : Fin n, x = gridCoord n k) :
    gridCoord n (coordIdx x hx) = x := by
  obtain ⟨k, rfl⟩ := hx
  have hsub : coordIdx (gridCoord n k) ⟨k, rfl⟩ = k := by
    apply Fin.ext
    change ((gridCoord n k + ((n : ℤ) - 1)) / 2).toNat = k.1
    rw [gridCoord_def]
    omega
  rw [hsub]

theorem coordIdx_gridCoord {n : ℕ} (k : Fin n)
    (hx : ∃ j : Fin n, gridCoord n k = gridCoord n j) :
    coordIdx (gridCoord n k) hx = k :=
  gridCoord_injective n (gridCoord_coordIdx hx)

/-- Computable equivalence identifying `Sticker n` with `Face × Fin n × Fin n`. -/
def equivFaceFin (n : ℕ) : Sticker n ≃ Face × Fin n × Fin n where
  toFun s :=
    (s.norm,
     coordIdx (s.pos s.norm.axisU) (s.coord_mem s.norm.axisU),
     coordIdx (s.pos s.norm.axisV) (s.coord_mem s.norm.axisV))
  invFun p :=
    { pos := fun a ↦
        if a = p.1.axis then p.1.sign * ((n : ℤ) - 1)
        else if a = p.1.axisU then gridCoord n p.2.1
        else gridCoord n p.2.2
      norm := p.1
      coord_mem := fun a ↦ by
        split_ifs with ha hu
        · cases p.1 with
          | F | R | U =>
            refine ⟨⟨n - 1, Nat.sub_lt (Fin.pos p.2.1) one_pos⟩, ?_⟩
            have h0 : 0 < n := Fin.pos p.2.1
            simp only [Face.sign, one_mul, gridCoord_def]
            omega
          | B | L | D =>
            refine ⟨⟨0, Fin.pos p.2.1⟩, ?_⟩
            simp only [Face.sign, neg_one_mul, gridCoord_def]
            omega
        · exact ⟨p.2.1, rfl⟩
        · exact ⟨p.2.2, rfl⟩
      on_face := by simp }
  left_inv s := by
    ext a
    · have hne := s.norm.frame_pairwise_ne
      rcases s.norm.axis_cases a with rfl | rfl | rfl
      · simp [s.on_face]
      · simp [hne.2.1, gridCoord_coordIdx]
      · simp [hne.2.2, hne.1.symm, gridCoord_coordIdx]
    · rfl
  right_inv p := by
    rcases p with ⟨f, k₁, k₂⟩
    have hne := f.frame_pairwise_ne
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · dsimp only
      have h1 : (if f.axisU = f.axis then f.sign * ((n : ℤ) - 1)
          else if f.axisU = f.axisU then gridCoord n k₁
          else gridCoord n k₂) = gridCoord n k₁ := by
        simp [hne.2.1]
      exact gridCoord_injective n (by rw [gridCoord_coordIdx, h1])
    · dsimp only
      have h2 : (if f.axisV = f.axis then f.sign * ((n : ℤ) - 1)
          else if f.axisV = f.axisU then gridCoord n k₁
          else gridCoord n k₂) = gridCoord n k₂ := by
        simp [hne.2.2, hne.1.symm]
      exact gridCoord_injective n (by rw [gridCoord_coordIdx, h2])

instance instDecidableEq (n : ℕ) : DecidableEq (Sticker n) :=
  fun s t ↦ decidable_of_iff (s.pos = t.pos ∧ s.norm = t.norm) (by
    constructor
    · rintro ⟨h1, h2⟩; exact Sticker.ext h1 h2
    · intro h; subst h; exact ⟨rfl, rfl⟩)

instance instFintype (n : ℕ) : Fintype (Sticker n) :=
  Fintype.ofEquiv (Face × Fin n × Fin n) (equivFaceFin n).symm

/-- An $n \times n \times n$ Rubik's Cube has exactly $6 n^2$ stickers. -/
@[simp, grind =]
theorem card_sticker (n : ℕ) : Fintype.card (Sticker n) = 6 * n ^ 2 := by
  rw [Fintype.card_congr (equivFaceFin n), Fintype.card_prod, Fintype.card_prod,
    Face.card_face, Fintype.card_fin]
  ring

end Sticker

/-! ### Slice Coordinates, Slice Rotations, and the Cube Group $\mathbf{G}_n$ -/

/-- The lattice coordinate along `f.axis` of the `k`-th slice measured inward from face `f`
(`k = 0` is the outer face `f`). -/
def sliceCoord (n : ℕ) (f : Face) (k : Fin n) : ℤ :=
  f.sign * ((n : ℤ) - 1 - 2 * (k : ℤ))

theorem sliceCoord_def (n : ℕ) (f : Face) (k : Fin n) :
    sliceCoord n f k = f.sign * ((n : ℤ) - 1 - 2 * (k : ℤ)) := rfl

@[grind =]
theorem sliceCoord_zero (n : ℕ) (hn : 0 < n) (f : Face) :
    sliceCoord n f ⟨0, hn⟩ = f.sign * ((n : ℤ) - 1) := by
  simp [sliceCoord_def]

theorem sliceCoord_opp (n : ℕ) (f : Face) (k : Fin n) :
    sliceCoord n f.opp ⟨n - 1 - k.1, by omega⟩ = sliceCoord n f k := by
  have hk : (k.1 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have h1 : ((n - 1 - k.1 : ℕ) : ℤ) = (n : ℤ) - 1 - (k : ℤ) := by omega
  simp only [sliceCoord_def, Face.sign_opp, h1]
  ring

/-- Single-sticker conditional 90-degree slice step. -/
def sliceStep (n : ℕ) (f : Face) (k : Fin n) (s : Sticker n) : Sticker n :=
  if s.pos f.axis = sliceCoord n f k then
    { pos := rotVec f s.pos
      norm := rotFace f s.norm
      coord_mem := rotVec_coord_mem f s.pos n s.coord_mem
      on_face := rotVec_on_face f s.pos s.norm n s.on_face }
  else s

/-- Cancellation of opposite slice steps in `sliceTurn`. -/
theorem sliceStep_opp_cancel (n : ℕ) (f : Face) (k : Fin n) (s : Sticker n) :
    sliceStep n f.opp ⟨n - 1 - k.1, by have hk := k.isLt; omega⟩ (sliceStep n f k s) = s := by
  dsimp only [sliceStep]
  by_cases h : s.pos f.axis = sliceCoord n f k
  · simp only [h, ↓reduceIte, Face.axis_opp, rotVec_axis, sliceCoord_opp,
      rotVec_opp', rotFace_opp']
  · simp only [h, ↓reduceIte, Face.axis_opp, sliceCoord_opp]

/-- Clockwise 90-degree rotation of the `k`-th slice inward from face `f` (`0`-indexed). -/
def sliceTurn (n : ℕ) (f : Face) (k : Fin n) : Equiv.Perm (Sticker n) where
  toFun := sliceStep n f k
  invFun := sliceStep n f.opp ⟨n - 1 - k.1, by have hk := k.isLt; omega⟩
  left_inv s := sliceStep_opp_cancel n f k s
  right_inv s := by
    have hk : k.1 < n := k.isLt
    have h := sliceStep_opp_cancel n f.opp ⟨n - 1 - k.1, by omega⟩ s
    have hsub : n - 1 - (n - 1 - k.1) = k.1 := Nat.sub_sub_self (by omega)
    have hidx : (⟨n - 1 - (n - 1 - k.1), by omega⟩ : Fin n) = k := Fin.ext hsub
    simpa only [Face.opp_opp, hidx] using h

@[simp, grind =]
theorem sliceTurn_apply_of_mem_pos {n : ℕ} {f : Face} {k : Fin n} {s : Sticker n}
    (hs : s.pos f.axis = sliceCoord n f k) :
    (sliceTurn n f k s).pos = rotVec f s.pos := by
  dsimp only [sliceTurn, Equiv.coe_fn_mk, sliceStep]
  simp [hs]

@[simp, grind =]
theorem sliceTurn_apply_of_mem_norm {n : ℕ} {f : Face} {k : Fin n} {s : Sticker n}
    (hs : s.pos f.axis = sliceCoord n f k) :
    (sliceTurn n f k s).norm = rotFace f s.norm := by
  dsimp only [sliceTurn, Equiv.coe_fn_mk, sliceStep]
  simp [hs]

@[grind =]
theorem sliceTurn_apply_of_not_mem {n : ℕ} {f : Face} {k : Fin n} {s : Sticker n}
    (hs : s.pos f.axis ≠ sliceCoord n f k) :
    sliceTurn n f k s = s := by
  dsimp only [sliceTurn, Equiv.coe_fn_mk, sliceStep]
  simp [hs]

theorem sliceTurn_inv (n : ℕ) (f : Face) (k : Fin n) :
    (sliceTurn n f k)⁻¹ = sliceTurn n f.opp ⟨n - 1 - k.1, by have hk := k.isLt; omega⟩ := by
  ext s
  all_goals rfl

theorem sliceTurn_pow_four (n : ℕ) (f : Face) (k : Fin n) :
    sliceTurn n f k ^ 4 = 1 := by
  have hp4 : ∀ s : Sticker n,
      (sliceTurn n f k ^ 4) s =
        sliceTurn n f k (sliceTurn n f k (sliceTurn n f k (sliceTurn n f k s))) := by
    intro s
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add, pow_one]
    simp [Equiv.Perm.mul_apply]
  ext s
  · rw [hp4 s]
    by_cases hs : s.pos f.axis = sliceCoord n f k
    · have hs1 : (sliceTurn n f k s).pos f.axis = sliceCoord n f k := by
        rw [sliceTurn_apply_of_mem_pos hs, rotVec_axis, hs]
      have hs2 : (sliceTurn n f k (sliceTurn n f k s)).pos f.axis = sliceCoord n f k := by
        rw [sliceTurn_apply_of_mem_pos hs1, rotVec_axis, hs1]
      have hs3 : (sliceTurn n f k (sliceTurn n f k (sliceTurn n f k s))).pos f.axis =
          sliceCoord n f k := by
        rw [sliceTurn_apply_of_mem_pos hs2, rotVec_axis, hs2]
      rw [sliceTurn_apply_of_mem_pos hs3, sliceTurn_apply_of_mem_pos hs2,
        sliceTurn_apply_of_mem_pos hs1, sliceTurn_apply_of_mem_pos hs]
      change (rotVec f)^[4] s.pos _ = s.pos _
      rw [rotVec_pow_four]
    · simp only [sliceTurn_apply_of_not_mem hs, Equiv.Perm.one_apply]
  · rw [hp4 s]
    by_cases hs : s.pos f.axis = sliceCoord n f k
    · have hs1 : (sliceTurn n f k s).pos f.axis = sliceCoord n f k := by
        rw [sliceTurn_apply_of_mem_pos hs, rotVec_axis, hs]
      have hs2 : (sliceTurn n f k (sliceTurn n f k s)).pos f.axis = sliceCoord n f k := by
        rw [sliceTurn_apply_of_mem_pos hs1, rotVec_axis, hs1]
      have hs3 : (sliceTurn n f k (sliceTurn n f k (sliceTurn n f k s))).pos f.axis =
          sliceCoord n f k := by
        rw [sliceTurn_apply_of_mem_pos hs2, rotVec_axis, hs2]
      rw [sliceTurn_apply_of_mem_norm hs3, sliceTurn_apply_of_mem_norm hs2,
        sliceTurn_apply_of_mem_norm hs1, sliceTurn_apply_of_mem_norm hs]
      change (rotFace f)^[4] s.norm = s.norm
      rw [rotFace_pow_four]
    · simp only [sliceTurn_apply_of_not_mem hs, Equiv.Perm.one_apply]

/-- Whole-cube clockwise 90-degree rotation viewed from face `f`. -/
def wholeRot (n : ℕ) (f : Face) : Equiv.Perm (Sticker n) where
  toFun s :=
    { pos := rotVec f s.pos
      norm := rotFace f s.norm
      coord_mem := rotVec_coord_mem f s.pos n s.coord_mem
      on_face := rotVec_on_face f s.pos s.norm n s.on_face }
  invFun s :=
    { pos := rotVec f.opp s.pos
      norm := rotFace f.opp s.norm
      coord_mem := rotVec_coord_mem f.opp s.pos n s.coord_mem
      on_face := rotVec_on_face f.opp s.pos s.norm n s.on_face }
  left_inv s := Sticker.ext (rotVec_opp' f s.pos) (rotFace_opp' f s.norm)
  right_inv s := Sticker.ext (rotVec_opp f s.pos) (rotFace_opp f s.norm)

@[simp, grind =]
theorem wholeRot_pos (n : ℕ) (f : Face) (s : Sticker n) :
    (wholeRot n f s).pos = rotVec f s.pos := rfl

@[simp, grind =]
theorem wholeRot_norm (n : ℕ) (f : Face) (s : Sticker n) :
    (wholeRot n f s).norm = rotFace f s.norm := rfl

theorem wholeRot_inv (n : ℕ) (f : Face) : (wholeRot n f)⁻¹ = wholeRot n f.opp := by
  ext s
  all_goals rfl

/-- Conjugating a slice turn `sliceTurn n g k` by a whole-cube rotation `wholeRot n f` yields
`sliceTurn n (rotFace f g) k`. -/
theorem wholeRot_conj_sliceTurn (n : ℕ) (f g : Face) (k : Fin n) :
    wholeRot n f * sliceTurn n g k * (wholeRot n f)⁻¹ = sliceTurn n (rotFace f g) k := by
  have hrotVec_eq : ∀ (f g : Face) (v : Axis → ℤ),
      rotVec f (rotVec g (rotVec f.opp v)) = rotVec (rotFace f g) v := by
    intro f g v
    funext a
    cases f
    all_goals cases g
    all_goals cases a
    all_goals simp [rotVec, rotFace, Face.opp]
  have hrotFace_eq : ∀ (f g h : Face),
      rotFace f (rotFace g (rotFace f.opp h)) = rotFace (rotFace f g) h := by
    intro f g h
    cases f
    all_goals cases g
    all_goals cases h
    all_goals rfl
  have hmem : ∀ (f g : Face) (s : Sticker n),
      (rotVec f.opp s.pos) g.axis = sliceCoord n g k ↔
        s.pos (rotFace f g).axis = sliceCoord n (rotFace f g) k := by
    intro f g s
    cases f
    all_goals cases g
    all_goals simp only [rotVec, rotFace, Face.opp, Face.axis, Face.sign, sliceCoord_def]
    all_goals constructor
    all_goals intro h
    all_goals omega
  ext s
  · simp only [Equiv.Perm.mul_apply, wholeRot_inv]
    by_cases hs : s.pos (rotFace f g).axis = sliceCoord n (rotFace f g) k
    · have hs' : (wholeRot n f.opp s).pos g.axis = sliceCoord n g k := (hmem f g s).mpr hs
      rw [wholeRot_pos, sliceTurn_apply_of_mem_pos hs', wholeRot_pos, hrotVec_eq,
        sliceTurn_apply_of_mem_pos hs]
    · have hs' : (wholeRot n f.opp s).pos g.axis ≠ sliceCoord n g k := by
        rw [wholeRot_pos]; exact (not_congr (hmem f g s)).mpr hs
      rw [wholeRot_pos, sliceTurn_apply_of_not_mem hs', wholeRot_pos, rotVec_opp,
        sliceTurn_apply_of_not_mem hs]
  · simp only [Equiv.Perm.mul_apply, wholeRot_inv]
    by_cases hs : s.pos (rotFace f g).axis = sliceCoord n (rotFace f g) k
    · have hs' : (wholeRot n f.opp s).pos g.axis = sliceCoord n g k := (hmem f g s).mpr hs
      rw [wholeRot_norm, sliceTurn_apply_of_mem_norm hs', wholeRot_norm, hrotFace_eq,
        sliceTurn_apply_of_mem_norm hs]
    · have hs' : (wholeRot n f.opp s).pos g.axis ≠ sliceCoord n g k := by
        rw [wholeRot_pos]; exact (not_congr (hmem f g s)).mpr hs
      rw [wholeRot_norm, sliceTurn_apply_of_not_mem hs', wholeRot_norm, rotFace_opp,
        sliceTurn_apply_of_not_mem hs]

/-- Disjoint parallel slices along the same axis commute. -/
theorem commute_sliceTurn_of_ne {n : ℕ} {f g : Face} (hax : f.axis = g.axis)
    {i j : Fin n} (hne : sliceCoord n f i ≠ sliceCoord n g j) :
    Commute (sliceTurn n f i) (sliceTurn n g j) := by
  rw [commute_iff_eq]
  ext s
  · simp only [Equiv.Perm.mul_apply]
    by_cases hf : s.pos f.axis = sliceCoord n f i
    · have hg : s.pos g.axis ≠ sliceCoord n g j := fun h ↦ hne (hf.symm.trans (hax ▸ h))
      have hfg : (sliceTurn n f i s).pos g.axis ≠ sliceCoord n g j := by
        rw [sliceTurn_apply_of_mem_pos hf, ← hax, rotVec_axis, hf]
        exact hne
      rw [sliceTurn_apply_of_not_mem hfg, sliceTurn_apply_of_not_mem hg]
    · by_cases hg : s.pos g.axis = sliceCoord n g j
      · have hgf : (sliceTurn n g j s).pos f.axis ≠ sliceCoord n f i := by
          rw [sliceTurn_apply_of_mem_pos hg, hax, rotVec_axis, hg]
          exact hne.symm
        rw [sliceTurn_apply_of_not_mem hf, sliceTurn_apply_of_not_mem hgf]
      · simp only [sliceTurn_apply_of_not_mem hg, sliceTurn_apply_of_not_mem hf]
  · simp only [Equiv.Perm.mul_apply]
    by_cases hf : s.pos f.axis = sliceCoord n f i
    · have hg : s.pos g.axis ≠ sliceCoord n g j := fun h ↦ hne (hf.symm.trans (hax ▸ h))
      have hfg : (sliceTurn n f i s).pos g.axis ≠ sliceCoord n g j := by
        rw [sliceTurn_apply_of_mem_pos hf, ← hax, rotVec_axis, hf]
        exact hne
      rw [sliceTurn_apply_of_not_mem hfg, sliceTurn_apply_of_not_mem hg]
    · by_cases hg : s.pos g.axis = sliceCoord n g j
      · have hgf : (sliceTurn n g j s).pos f.axis ≠ sliceCoord n f i := by
          rw [sliceTurn_apply_of_mem_pos hg, hax, rotVec_axis, hg]
          exact hne.symm
        rw [sliceTurn_apply_of_not_mem hf, sliceTurn_apply_of_not_mem hgf]
      · simp only [sliceTurn_apply_of_not_mem hg, sliceTurn_apply_of_not_mem hf]

private lemma sliceCoord_ne_of_lt_half {n : ℕ} (f : Face) (k₁ k₂ : Fin (n / 2))
    (hne : k₁ ≠ k₂) :
    sliceCoord n f ⟨k₁.1, Nat.lt_of_lt_of_le k₁.2 (Nat.div_le_self n 2)⟩ ≠
      sliceCoord n f ⟨k₂.1, Nat.lt_of_lt_of_le k₂.2 (Nat.div_le_self n 2)⟩ := by
  intro heq
  apply hne
  apply Fin.ext
  have hsq := congrArg (f.sign * ·) heq
  simp only [sliceCoord_def] at hsq
  have hs1 : f.sign * (f.sign * ((n : ℤ) - 1 - 2 * (k₁.1 : ℤ))) =
      (n : ℤ) - 1 - 2 * (k₁.1 : ℤ) := by rw [← mul_assoc, f.sign_sq, one_mul]
  have hs2 : f.sign * (f.sign * ((n : ℤ) - 1 - 2 * (k₂.1 : ℤ))) =
      (n : ℤ) - 1 - 2 * (k₂.1 : ℤ) := by rw [← mul_assoc, f.sign_sq, one_mul]
  omega

private lemma sliceCoord_ne_opp_of_lt_half {n : ℕ} (f : Face) (k₁ k₂ : Fin (n / 2)) :
    sliceCoord n f ⟨k₁.1, Nat.lt_of_lt_of_le k₁.2 (Nat.div_le_self n 2)⟩ ≠
      sliceCoord n f.opp ⟨k₂.1, Nat.lt_of_lt_of_le k₂.2 (Nat.div_le_self n 2)⟩ := by
  intro heq
  have hsq := congrArg (f.sign * ·) heq
  simp only [sliceCoord_def, Face.sign_opp] at hsq
  have hs1 : f.sign * (f.sign * ((n : ℤ) - 1 - 2 * (k₁.1 : ℤ))) =
      (n : ℤ) - 1 - 2 * (k₁.1 : ℤ) := by rw [← mul_assoc, f.sign_sq, one_mul]
  have hs2 : f.sign * (-f.sign * ((n : ℤ) - 1 - 2 * (k₂.1 : ℤ))) =
      -((n : ℤ) - 1 - 2 * (k₂.1 : ℤ)) := by
    calc f.sign * (-f.sign * ((n : ℤ) - 1 - 2 * (k₂.1 : ℤ)))
        = -(f.sign * f.sign) * ((n : ℤ) - 1 - 2 * (k₂.1 : ℤ)) := by ring
      _ = -((n : ℤ) - 1 - 2 * (k₂.1 : ℤ)) := by rw [f.sign_sq]; ring
  have hk1 := k₁.2
  have hk2 := k₂.2
  omega

/-- Combined opposite-slice pair `sliceTurn n f k * (sliceTurn n f.opp k)⁻¹` used to reconcile
central-slice turns on odd cubes. -/
def halfSlicePair (n : ℕ) (f : Face) (k : Fin (n / 2)) : Equiv.Perm (Sticker n) :=
  sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ *
    (sliceTurn n f.opp ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩)⁻¹

theorem halfSlicePair_def (n : ℕ) (f : Face) (k : Fin (n / 2)) :
    halfSlicePair n f k =
      sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ *
        (sliceTurn n f.opp ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩)⁻¹ := rfl

private lemma sliceTurn_opp_inv_eq {n : ℕ} (f : Face) (k : Fin (n / 2)) :
    (sliceTurn n f.opp ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩)⁻¹ =
      sliceTurn n f
        ⟨n - 1 - k.1, by have hk := k.2; have hdiv := Nat.div_le_self n 2; omega⟩ := by
  rw [sliceTurn_inv, Face.opp_opp]

private lemma sliceCoord_f_rev_eq_opp {n : ℕ} (f : Face) (k : Fin (n / 2)) :
    sliceCoord n f
        ⟨n - 1 - k.1, by have hk := k.2; have hdiv := Nat.div_le_self n 2; omega⟩ =
      sliceCoord n f.opp ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by
  have hk := k.2
  have hdiv := Nat.div_le_self n 2
  have h := sliceCoord_opp n f.opp ⟨k.1, Nat.lt_of_lt_of_le hk hdiv⟩
  rwa [Face.opp_opp] at h

private lemma halfSlicePair_apply_of_mem_f {n : ℕ} {f : Face} {k : Fin (n / 2)} {t : Sticker n}
    (ht : t.pos f.axis = sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩) :
    (halfSlicePair n f k t).pos = rotVec f t.pos ∧
      (halfSlicePair n f k t).norm = rotFace f t.norm := by
  have hnot_opp : t.pos f.axis ≠
      sliceCoord n f
        ⟨n - 1 - k.1, by have hk := k.2; have hdiv := Nat.div_le_self n 2; omega⟩ := by
    rw [sliceCoord_f_rev_eq_opp]
    exact ht ▸ sliceCoord_ne_opp_of_lt_half f k k
  have hinv_fix :
      (sliceTurn n f.opp ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩)⁻¹ t = t := by
    rw [sliceTurn_opp_inv_eq]
    exact sliceTurn_apply_of_not_mem hnot_opp
  simp only [halfSlicePair, Equiv.Perm.mul_apply, hinv_fix]
  exact ⟨sliceTurn_apply_of_mem_pos ht, sliceTurn_apply_of_mem_norm ht⟩

private lemma halfSlicePair_apply_of_mem_opp {n : ℕ} {f : Face} {k : Fin (n / 2)} {t : Sticker n}
    (ht : t.pos f.axis =
      sliceCoord n f.opp ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩) :
    (halfSlicePair n f k t).pos = rotVec f t.pos ∧
      (halfSlicePair n f k t).norm = rotFace f t.norm := by
  have hk := k.2
  have hdiv := Nat.div_le_self n 2
  have hk_lt : k.1 < n := Nat.lt_of_lt_of_le hk hdiv
  have ht_inv : t.pos f.axis =
      sliceCoord n f ⟨n - 1 - k.1, by omega⟩ := by
    rw [sliceCoord_f_rev_eq_opp]
    exact ht
  have hinv_pos := sliceTurn_apply_of_mem_pos
    (f := f) (k := ⟨n - 1 - k.1, by omega⟩) (s := t) ht_inv
  have hinv_norm := sliceTurn_apply_of_mem_norm
    (f := f) (k := ⟨n - 1 - k.1, by omega⟩) (s := t) ht_inv
  have hnot_f :
      ((sliceTurn n f.opp ⟨k.1, hk_lt⟩)⁻¹ t).pos f.axis ≠
        sliceCoord n f ⟨k.1, hk_lt⟩ := by
    rw [sliceTurn_opp_inv_eq, hinv_pos, rotVec_axis, ht]
    exact (sliceCoord_ne_opp_of_lt_half f k k).symm
  have hstep1 :
      sliceTurn n f ⟨k.1, hk_lt⟩ ((sliceTurn n f.opp ⟨k.1, hk_lt⟩)⁻¹ t) =
        (sliceTurn n f.opp ⟨k.1, hk_lt⟩)⁻¹ t :=
    sliceTurn_apply_of_not_mem hnot_f
  rw [halfSlicePair, Equiv.Perm.mul_apply, hstep1, sliceTurn_opp_inv_eq]
  exact ⟨hinv_pos, hinv_norm⟩

private lemma halfSlicePair_apply_of_not_mem {n : ℕ} {f : Face} {k : Fin (n / 2)} {t : Sticker n}
    (ht1 : t.pos f.axis ≠ sliceCoord n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩)
    (ht2 : t.pos f.axis ≠
      sliceCoord n f.opp ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩) :
    halfSlicePair n f k t = t := by
  have hk := k.2
  have hdiv := Nat.div_le_self n 2
  have hinv_fix :
      (sliceTurn n f.opp ⟨k.1, Nat.lt_of_lt_of_le hk hdiv⟩)⁻¹ t = t := by
    rw [sliceTurn_opp_inv_eq]
    refine sliceTurn_apply_of_not_mem ?_
    rw [sliceCoord_f_rev_eq_opp]
    exact ht2
  simp only [halfSlicePair, Equiv.Perm.mul_apply, hinv_fix]
  exact sliceTurn_apply_of_not_mem ht1

/-- On an odd cube (`Odd n`), the whole-cube rotation `wholeRot n f` factors as the product of
the central slice rotation and all parallel non-central slice rotations `halfSlicePair n f k`. -/
theorem wholeRot_eq_prod_slices {n : ℕ} (hn : Odd n) (f : Face) :
    wholeRot n f =
      sliceTurn n f ⟨n / 2, Nat.div_lt_self hn.pos one_lt_two⟩ *
        ((List.finRange (n / 2)).map (halfSlicePair n f)).prod := by
  obtain ⟨m, rfl⟩ := hn
  have hdiv : (2 * m + 1) / 2 = m := by omega
  have hmid :
      sliceCoord (2 * m + 1) f ⟨(2 * m + 1) / 2, Nat.div_lt_self (by omega) one_lt_two⟩ = 0 := by
    simp only [sliceCoord_def, hdiv]
    push_cast
    ring_nf
  have hpos_mem : ∀ k : Fin ((2 * m + 1) / 2),
      sliceCoord (2 * m + 1) f
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self (2 * m + 1) 2)⟩ ≠ 0 ∧
        sliceCoord (2 * m + 1) f.opp
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self (2 * m + 1) 2)⟩ ≠ 0 := by
    intro k
    have hk := k.2
    have hnz : ((2 * m + 1 : ℕ) : ℤ) - 1 - 2 * (k.1 : ℤ) ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · simp only [sliceCoord_def]; exact mul_ne_zero f.sign_ne_zero hnz
    · simp only [sliceCoord_def, Face.sign_opp]
      exact mul_ne_zero (neg_ne_zero.mpr f.sign_ne_zero) hnz
  have hlist_fix : ∀ (L : List (Fin ((2 * m + 1) / 2))) {t : Sticker (2 * m + 1)},
      (∀ k ∈ L, t.pos f.axis ≠
        sliceCoord (2 * m + 1) f
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self (2 * m + 1) 2)⟩ ∧
        t.pos f.axis ≠ sliceCoord (2 * m + 1) f.opp
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self (2 * m + 1) 2)⟩) →
      (L.map (halfSlicePair (2 * m + 1) f)).prod t = t := by
    intro L t hL
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
        ih (fun k hk ↦ hL k (List.mem_cons_of_mem a hk))]
      exact halfSlicePair_apply_of_not_mem
        (hL a List.mem_cons_self).1 (hL a List.mem_cons_self).2
  have prod_apply : ∀ s : Sticker (2 * m + 1),
      ((sliceTurn (2 * m + 1) f ⟨(2 * m + 1) / 2, Nat.div_lt_self (by omega) one_lt_two⟩ *
        ((List.finRange ((2 * m + 1) / 2)).map (halfSlicePair (2 * m + 1) f)).prod) s).pos =
        rotVec f s.pos ∧
      ((sliceTurn (2 * m + 1) f ⟨(2 * m + 1) / 2, Nat.div_lt_self (by omega) one_lt_two⟩ *
        ((List.finRange ((2 * m + 1) / 2)).map (halfSlicePair (2 * m + 1) f)).prod) s).norm =
        rotFace f s.norm := by
    intro s
    obtain ⟨j, hj⟩ := s.coord_mem f.axis
    have hj_val : s.pos f.axis = 2 * (j.1 : ℤ) - (((2 * m + 1 : ℕ) : ℤ) - 1) :=
      hj.trans (gridCoord_def _ j)
    have hcases : s.pos f.axis = 0 ∨
        ∃ k₀ : Fin ((2 * m + 1) / 2),
          s.pos f.axis = sliceCoord (2 * m + 1) f
            ⟨k₀.1, Nat.lt_of_lt_of_le k₀.2 (Nat.div_le_self _ 2)⟩ ∨
          s.pos f.axis = sliceCoord (2 * m + 1) f.opp
            ⟨k₀.1, Nat.lt_of_lt_of_le k₀.2 (Nat.div_le_self _ 2)⟩ := by
      rcases lt_trichotomy j.1 ((2 * m + 1) / 2) with hlt | heq | hgt
      · right
        rcases f.sign_eq_one_or_neg_one with hf1 | hf1
        · refine ⟨⟨j.1, hlt⟩, Or.inr ?_⟩
          have hf_opp : f.opp.sign = -1 := by rw [Face.sign_opp, hf1]
          simp only [sliceCoord_def, hf_opp]; omega
        · refine ⟨⟨j.1, hlt⟩, Or.inl ?_⟩
          simp only [sliceCoord_def, hf1]; omega
      · left; omega
      · right
        have hrev : (2 * m + 1) - 1 - j.1 < (2 * m + 1) / 2 := by omega
        rcases f.sign_eq_one_or_neg_one with hf1 | hf1
        · refine ⟨⟨(2 * m + 1) - 1 - j.1, hrev⟩, Or.inl ?_⟩
          simp only [sliceCoord_def, hf1]; omega
        · refine ⟨⟨(2 * m + 1) - 1 - j.1, hrev⟩, Or.inr ?_⟩
          have hf_opp : f.opp.sign = 1 := by rw [Face.sign_opp, hf1]; decide
          simp only [sliceCoord_def, hf_opp]; omega
    rcases hcases with h0 | ⟨k₀, hk₀ | hk₀⟩
    · rw [Equiv.Perm.mul_apply, hlist_fix _ (fun k _ ↦
        ⟨h0 ▸ (hpos_mem k).1.symm, h0 ▸ (hpos_mem k).2.symm⟩)]
      exact ⟨sliceTurn_apply_of_mem_pos (h0.trans hmid.symm),
        sliceTurn_apply_of_mem_norm (h0.trans hmid.symm)⟩
    · have hlist_rot : ∀ (L : List (Fin ((2 * m + 1) / 2))), k₀ ∈ L → L.Nodup →
          ((L.map (halfSlicePair (2 * m + 1) f)).prod s).pos = rotVec f s.pos ∧
          ((L.map (halfSlicePair (2 * m + 1) f)).prod s).norm = rotFace f s.norm := by
        intro L hkL hnd
        induction L with
        | nil => simp at hkL
        | cons a L ih =>
          rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
          rcases List.mem_cons.mp hkL with rfl | hmem
          · have htail := hlist_fix L (t := s) fun k hk ↦ by
              have hne : k₀ ≠ k := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ hk)
              exact ⟨hk₀ ▸ sliceCoord_ne_of_lt_half f k₀ k hne,
                hk₀ ▸ sliceCoord_ne_opp_of_lt_half f k₀ k⟩
            rw [htail]
            exact halfSlicePair_apply_of_mem_f hk₀
          · obtain ⟨hp, hn'⟩ := ih hmem (List.nodup_cons.mp hnd).2
            have hne : k₀ ≠ a := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ hmem)
            have hnot_f : ((L.map (halfSlicePair (2 * m + 1) f)).prod s).pos f.axis ≠
                sliceCoord (2 * m + 1) f ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.div_le_self _ 2)⟩ := by
              rw [hp, rotVec_axis, hk₀]; exact sliceCoord_ne_of_lt_half f k₀ a hne
            have hnot_opp : ((L.map (halfSlicePair (2 * m + 1) f)).prod s).pos f.axis ≠
                sliceCoord (2 * m + 1) f.opp
                  ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.div_le_self _ 2)⟩ := by
              rw [hp, rotVec_axis, hk₀]; exact sliceCoord_ne_opp_of_lt_half f k₀ a
            rw [halfSlicePair_apply_of_not_mem hnot_f hnot_opp]
            exact ⟨hp, hn'⟩
      obtain ⟨hpos, hnorm⟩ := hlist_rot _ (List.mem_finRange k₀) (List.nodup_finRange _)
      have hnot_mid : (((List.finRange ((2 * m + 1) / 2)).map
          (halfSlicePair (2 * m + 1) f)).prod s).pos f.axis ≠
            sliceCoord (2 * m + 1) f ⟨(2 * m + 1) / 2, Nat.div_lt_self (by omega) one_lt_two⟩ := by
        rw [hpos, rotVec_axis, hmid, hk₀]
        exact (hpos_mem k₀).1
      rw [Equiv.Perm.mul_apply, sliceTurn_apply_of_not_mem hnot_mid]
      exact ⟨hpos, hnorm⟩
    · have hlist_rot : ∀ (L : List (Fin ((2 * m + 1) / 2))), k₀ ∈ L → L.Nodup →
          ((L.map (halfSlicePair (2 * m + 1) f)).prod s).pos = rotVec f s.pos ∧
          ((L.map (halfSlicePair (2 * m + 1) f)).prod s).norm = rotFace f s.norm := by
        intro L hkL hnd
        induction L with
        | nil => simp at hkL
        | cons a L ih =>
          rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
          rcases List.mem_cons.mp hkL with rfl | hmem
          · have htail := hlist_fix L (t := s) fun k hk ↦ by
              have hne : k₀ ≠ k := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ hk)
              exact ⟨hk₀ ▸ (sliceCoord_ne_opp_of_lt_half f k k₀).symm,
                hk₀ ▸ sliceCoord_ne_of_lt_half f.opp k₀ k hne⟩
            rw [htail]
            exact halfSlicePair_apply_of_mem_opp hk₀
          · obtain ⟨hp, hn'⟩ := ih hmem (List.nodup_cons.mp hnd).2
            have hne : k₀ ≠ a := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ hmem)
            have hnot_f : ((L.map (halfSlicePair (2 * m + 1) f)).prod s).pos f.axis ≠
                sliceCoord (2 * m + 1) f ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.div_le_self _ 2)⟩ := by
              rw [hp, rotVec_axis, hk₀]; exact (sliceCoord_ne_opp_of_lt_half f a k₀).symm
            have hnot_opp : ((L.map (halfSlicePair (2 * m + 1) f)).prod s).pos f.axis ≠
                sliceCoord (2 * m + 1) f.opp
                  ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.div_le_self _ 2)⟩ := by
              rw [hp, rotVec_axis, hk₀]; exact sliceCoord_ne_of_lt_half f.opp k₀ a hne
            rw [halfSlicePair_apply_of_not_mem hnot_f hnot_opp]
            exact ⟨hp, hn'⟩
      obtain ⟨hpos, hnorm⟩ := hlist_rot _ (List.mem_finRange k₀) (List.nodup_finRange _)
      have hnot_mid : (((List.finRange ((2 * m + 1) / 2)).map
          (halfSlicePair (2 * m + 1) f)).prod s).pos f.axis ≠
            sliceCoord (2 * m + 1) f ⟨(2 * m + 1) / 2, Nat.div_lt_self (by omega) one_lt_two⟩ := by
        rw [hpos, rotVec_axis, hmid, hk₀]
        exact (hpos_mem k₀).2
      rw [Equiv.Perm.mul_apply, sliceTurn_apply_of_not_mem hnot_mid]
      exact ⟨hpos, hnorm⟩
  ext s a
  · exact congrFun (prod_apply s).1.symm a
  · exact (prod_apply s).2.symm

/-- Outer face turn (`slice 0`) of face `f` on an $n \times n \times n$ cube (`0 < n`). -/
def faceTurn (n : ℕ) (hn : 0 < n) (f : Face) : Equiv.Perm (Sticker n) :=
  sliceTurn n f ⟨0, hn⟩

theorem faceTurn_def (n : ℕ) (hn : 0 < n) (f : Face) :
    faceTurn n hn f = sliceTurn n f ⟨0, hn⟩ := rfl

/-- The homomorphism `φ : M_n →* Equiv.Perm (Sticker n)` sending each slice generator `(f, k)`
with `k < n / 2` to the slice rotation `sliceTurn n f k`. -/
noncomputable def sliceTurnHom (n : ℕ) : FreeGroup (Face × Fin (n / 2)) →* Equiv.Perm (Sticker n) :=
  FreeGroup.lift fun fk ↦
    sliceTurn n fk.1 ⟨fk.2.1, Nat.lt_of_lt_of_le fk.2.2 (Nat.div_le_self n 2)⟩

theorem sliceTurnHom_def (n : ℕ) :
    sliceTurnHom n = FreeGroup.lift
      (fun fk : Face × Fin (n / 2) ↦
        sliceTurn n fk.1 ⟨fk.2.1, Nat.lt_of_lt_of_le fk.2.2 (Nat.div_le_self n 2)⟩) := rfl

@[simp, grind =]
theorem sliceTurnHom_of (n : ℕ) (f : Face) (k : Fin (n / 2)) :
    sliceTurnHom n (FreeGroup.of (f, k)) =
      sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ := by
  simp [sliceTurnHom_def]

/-- The symmetry group $\mathbf{G}_n \le \mathrm{Sym}(\mathrm{Sticker}\, n)$ of valid move
permutations of the $n \times n \times n$ Rubik's Cube. -/
noncomputable def CubeGroup (n : ℕ) : Subgroup (Equiv.Perm (Sticker n)) :=
  (sliceTurnHom n).range

theorem cubeGroup_def (n : ℕ) : CubeGroup n = (sliceTurnHom n).range := rfl

theorem cubeGroup_eq_closure (n : ℕ) :
    CubeGroup n = Subgroup.closure
      {σ : Equiv.Perm (Sticker n) |
        ∃ (f : Face) (k : Fin (n / 2)),
          σ = sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩} := by
  apply le_antisymm
  · rw [cubeGroup_def, MonoidHom.range_eq_map, ← FreeGroup.closure_range_of,
      MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨⟨f, k⟩, rfl⟩, rfl⟩
    exact Subgroup.subset_closure ⟨f, k, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨f, k, rfl⟩
    exact ⟨FreeGroup.of (f, k), sliceTurnHom_of n f k⟩

theorem sliceTurn_mem_cubeGroup (n : ℕ) (f : Face) (k : Fin (n / 2)) :
    sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩ ∈ CubeGroup n :=
  ⟨FreeGroup.of (f, k), sliceTurnHom_of n f k⟩

theorem faceTurn_mem_cubeGroup {n : ℕ} (hn : 2 ≤ n) (f : Face) :
    faceTurn n (by omega) f ∈ CubeGroup n :=
  sliceTurn_mem_cubeGroup n f ⟨0, Nat.div_pos hn two_pos⟩

/-- Scoped typeclass instance `instFintypeCubeGroup`. -/
noncomputable scoped instance instFintypeCubeGroup (n : ℕ) : Fintype (CubeGroup n) :=
  Fintype.ofFinite (CubeGroup n)

/-! ### Physical Sticker Colorings and Physically Distinct Valid Configurations -/

/-- A sticker coloring of the $n \times n \times n$ cube assigning a face color to every sticker
position. -/
abbrev CubeColoring (n : ℕ) := Sticker n → Face

/-- Left action of sticker permutations on sticker colorings via `(g • c) s = c (g⁻¹ s)`. -/
scoped instance instMulActionCubeColoring (n : ℕ) :
    MulAction (Equiv.Perm (Sticker n)) (CubeColoring n) where
  smul g c s := c (g⁻¹ s)
  one_smul c := by funext s; rfl
  mul_smul g h c := by
    funext s
    change c ((g * h)⁻¹ s) = c (h⁻¹ (g⁻¹ s))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

@[simp, grind =]
theorem perm_smul_coloring {n : ℕ} (g : Equiv.Perm (Sticker n)) (c : CubeColoring n)
    (s : Sticker n) : (g • c) s = c (g⁻¹ s) := rfl

/-- Scoped typeclass instance `instMulActionCubeGroupColoring`. -/
noncomputable scoped instance instMulActionCubeGroupColoring (n : ℕ) :
    MulAction (CubeGroup n) (CubeColoring n) :=
  MulAction.compHom (CubeColoring n) (CubeGroup n).subtype

@[simp, grind =]
theorem cubeGroup_smul_coloring {n : ℕ} (g : CubeGroup n) (c : CubeColoring n) (s : Sticker n) :
    (g • c) s = c (g.1⁻¹ s) := rfl

/-- The solved monochromatic-faces coloring sending each sticker `s` to its face `s.norm`. -/
def solvedColoring (n : ℕ) : CubeColoring n := fun s ↦ s.norm

@[simp, grind =]
theorem solvedColoring_apply (n : ℕ) (s : Sticker n) : solvedColoring n s = s.norm := rfl

/-- The space $\mathcal{S}_{\mathrm{phys}}(n)$ of physically distinct valid configurations
reachable from the solved state. -/
noncomputable def PhysConfig (n : ℕ) : Set (CubeColoring n) :=
  MulAction.orbit (CubeGroup n) (solvedColoring n)

theorem physConfig_def (n : ℕ) :
    PhysConfig n = MulAction.orbit (CubeGroup n) (solvedColoring n) := rfl

@[simp, grind =]
theorem mem_physConfig_iff {n : ℕ} {c : CubeColoring n} :
    c ∈ PhysConfig n ↔ ∃ g : CubeGroup n, g • solvedColoring n = c :=
  Iff.rfl

/-- Scoped typeclass instance `instFintypePhysConfig`. -/
noncomputable scoped instance instFintypePhysConfig (n : ℕ) : Fintype (PhysConfig n) :=
  Fintype.ofFinite (PhysConfig n)

/-- The finite set of slice quarter-turn generators `(f, k)` (`k < n / 2`) in `CubeGroup n`. -/
noncomputable def quarterTurnGenSet (n : ℕ) : Finset (CubeGroup n) :=
  Finset.univ.image fun p : Face × Fin (n / 2) ↦
    ⟨sliceTurn n p.1 ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (Nat.div_le_self n 2)⟩,
      sliceTurn_mem_cubeGroup n p.1 p.2⟩

theorem quarterTurnGenSet_def (n : ℕ) :
    quarterTurnGenSet n = Finset.univ.image (fun p : Face × Fin (n / 2) ↦
      ⟨sliceTurn n p.1 ⟨p.2.1, Nat.lt_of_lt_of_le p.2.2 (Nat.div_le_self n 2)⟩,
        sliceTurn_mem_cubeGroup n p.1 p.2⟩) := rfl

theorem closure_quarterTurnGenSet (n : ℕ) :
    Subgroup.closure (quarterTurnGenSet n : Set (CubeGroup n)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨σ, hσ⟩ _
  rw [cubeGroup_eq_closure] at hσ
  have himg : ∀ (τ : Equiv.Perm (Sticker n)) (hτ : τ ∈ CubeGroup n),
      τ ∈ Subgroup.closure
        {ρ : Equiv.Perm (Sticker n) |
          ∃ (f : Face) (k : Fin (n / 2)),
            ρ = sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩} →
      (⟨τ, hτ⟩ : CubeGroup n) ∈
        Subgroup.closure (quarterTurnGenSet n : Set (CubeGroup n)) := by
    intro τ hτ hcl
    induction hcl using Subgroup.closure_induction with
    | mem ρ hρ =>
      obtain ⟨f, k, rfl⟩ := hρ
      exact Subgroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (f, k))))
    | one => exact Subgroup.one_mem _
    | mul x y hx hy ihx ihy =>
      have hx' : x ∈ CubeGroup n := (cubeGroup_eq_closure n).symm ▸ hx
      have hy' : y ∈ CubeGroup n := (cubeGroup_eq_closure n).symm ▸ hy
      exact Subgroup.mul_mem _ (ihx hx') (ihy hy')
    | inv x hx ihx =>
      have hx' : x ∈ CubeGroup n := (cubeGroup_eq_closure n).symm ▸ hx
      exact Subgroup.inv_mem _ (ihx hx')
  exact himg σ ((cubeGroup_eq_closure n).symm ▸ hσ) hσ

theorem card_quarterTurnGenSet_le (n : ℕ) : (quarterTurnGenSet n).card ≤ 3 * n := by
  calc (quarterTurnGenSet n).card ≤ Fintype.card (Face × Fin (n / 2)) := Finset.card_image_le
    _ = 6 * (n / 2) := by rw [Fintype.card_prod, Face.card_face, Fintype.card_fin]
    _ ≤ 3 * n := by omega

/-! ### Cubie Orbit Index Types -/

/-- Index type for internal slices `1 ≤ i < n / 2` (paper's `2 ≤ i ≤ ⌊n/2⌋`), indexing
coupled-edge and center-corner orbits. -/
def CoupledSliceIdx (n : ℕ) : Type :=
  { k : Fin (n / 2) // 1 ≤ k.1 }

/-- Scoped typeclass instance `instDecidableEqCoupledSliceIdx`. -/
scoped instance instDecidableEqCoupledSliceIdx (n : ℕ) : DecidableEq (CoupledSliceIdx n) :=
  Subtype.instDecidableEq

/-- Scoped typeclass instance `instFintypeCoupledSliceIdx`. -/
scoped instance instFintypeCoupledSliceIdx (n : ℕ) : Fintype (CoupledSliceIdx n) :=
  Subtype.fintype _

@[simp]
theorem card_coupledSliceIdx (n : ℕ) :
    Fintype.card (CoupledSliceIdx n) = n / 2 - 1 := by
  let e : CoupledSliceIdx n ≃ Fin (n / 2 - 1) :=
    { toFun := fun k ↦ ⟨k.1.1 - 1, Nat.sub_lt_sub_right k.2 k.1.isLt⟩
      invFun := fun j ↦ ⟨⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩, Nat.succ_pos j.1⟩
      left_inv := fun k ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel k.2))
      right_inv := fun j ↦ Fin.ext (Nat.add_sub_cancel j.1 1) }
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem card_coupledSliceIdx_odd {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    Fintype.card (CoupledSliceIdx n) = (n - 3) / 2 := by
  rw [card_coupledSliceIdx]; obtain ⟨m, rfl⟩ := hn; omega

theorem card_coupledSliceIdx_even {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) :
    Fintype.card (CoupledSliceIdx n) = (n - 2) / 2 := by
  rw [card_coupledSliceIdx]; obtain ⟨m, rfl⟩ := hn; omega

/-- Index type for non-outer half-cube slices `1 ≤ j < (n + 1) / 2` (paper's `2 ≤ j ≤ ⌈n/2⌉`),
including the central slice `(n - 1) / 2` when `Odd n`. -/
def CenterSliceIdx (n : ℕ) : Type :=
  { k : Fin ((n + 1) / 2) // 1 ≤ k.1 }

/-- Scoped typeclass instance `instDecidableEqCenterSliceIdx`. -/
scoped instance instDecidableEqCenterSliceIdx (n : ℕ) : DecidableEq (CenterSliceIdx n) :=
  Subtype.instDecidableEq

/-- Scoped typeclass instance `instFintypeCenterSliceIdx`. -/
scoped instance instFintypeCenterSliceIdx (n : ℕ) : Fintype (CenterSliceIdx n) :=
  Subtype.fintype _

@[simp]
theorem card_centerSliceIdx (n : ℕ) :
    Fintype.card (CenterSliceIdx n) = (n + 1) / 2 - 1 := by
  let e : CenterSliceIdx n ≃ Fin ((n + 1) / 2 - 1) :=
    { toFun := fun k ↦ ⟨k.1.1 - 1, Nat.sub_lt_sub_right k.2 k.1.isLt⟩
      invFun := fun j ↦ ⟨⟨j.1 + 1, Nat.add_lt_of_lt_sub j.isLt⟩, Nat.succ_pos j.1⟩
      left_inv := fun k ↦ Subtype.ext (Fin.ext (Nat.sub_add_cancel k.2))
      right_inv := fun j ↦ Fin.ext (Nat.add_sub_cancel j.1 1) }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Index type `(i, j)` for center-edge orbits (`1 ≤ i < n / 2`, `1 ≤ j < (n + 1) / 2`,
`j ≠ i`). -/
def CenterEdgeOrbitIdx (n : ℕ) : Type :=
  { p : CoupledSliceIdx n × CenterSliceIdx n // p.1.1.1 ≠ p.2.1.1 }

/-- Scoped typeclass instance `instDecidableEqCenterEdgeOrbitIdx`. -/
scoped instance instDecidableEqCenterEdgeOrbitIdx (n : ℕ) : DecidableEq (CenterEdgeOrbitIdx n) :=
  Subtype.instDecidableEq

/-- Scoped typeclass instance `instFintypeCenterEdgeOrbitIdx`. -/
scoped instance instFintypeCenterEdgeOrbitIdx (n : ℕ) : Fintype (CenterEdgeOrbitIdx n) :=
  Subtype.fintype _

theorem card_centerEdgeOrbitIdx_odd {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    Fintype.card (CenterEdgeOrbitIdx n) = (n - 3) ^ 2 / 4 := by
  classical
  have h1 : Fintype.card (CenterEdgeOrbitIdx n) =
      ∑ i : CoupledSliceIdx n, Fintype.card { j : CenterSliceIdx n // i.1.1 ≠ j.1.1 } := by
    let e : CenterEdgeOrbitIdx n ≃
        Σ i : CoupledSliceIdx n, { j : CenterSliceIdx n // i.1.1 ≠ j.1.1 } :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun s ↦ ⟨⟨s.1, s.2.1⟩, s.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ i : CoupledSliceIdx n,
      Fintype.card { j : CenterSliceIdx n // i.1.1 ≠ j.1.1 } = (n - 3) / 2 := by
    intro i
    let j₀ : CenterSliceIdx n := ⟨⟨i.1.1, by have := i.1.2; omega⟩, i.2⟩
    have hcomp : Fintype.card { j : CenterSliceIdx n // i.1.1 ≠ j.1.1 } =
        Fintype.card { j : CenterSliceIdx n // j ≠ j₀ } := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
      constructor
      · intro h hij; apply h; exact congrArg (fun x : CenterSliceIdx n ↦ x.1.1) hij.symm
      · intro h hij; apply h; exact Subtype.ext (Fin.ext hij.symm)
    rw [hcomp, Fintype.card_subtype_compl, card_centerSliceIdx, Fintype.card_unique]
    obtain ⟨m, rfl⟩ := hn
    omega
  simp only [h1, hfib, Finset.sum_const, Finset.card_univ,
    card_coupledSliceIdx_odd hn h3, smul_eq_mul]
  obtain ⟨m, rfl⟩ := hn
  have hm : 2 * m + 1 - 3 = 2 * (m - 1) := by omega
  have hd : 2 * (m - 1) / 2 = m - 1 := by omega
  rw [hm, hd]
  have hsq : (2 * (m - 1)) ^ 2 = 4 * ((m - 1) * (m - 1)) := by ring
  rw [hsq, Nat.mul_div_cancel_left _ (by decide)]

theorem card_centerEdgeOrbitIdx_even {n : ℕ} (hn : Even n) (h2 : 2 ≤ n) :
    Fintype.card (CenterEdgeOrbitIdx n) = (n - 2) * (n - 4) / 4 := by
  classical
  have h1 : Fintype.card (CenterEdgeOrbitIdx n) =
      ∑ i : CoupledSliceIdx n, Fintype.card { j : CenterSliceIdx n // i.1.1 ≠ j.1.1 } := by
    let e : CenterEdgeOrbitIdx n ≃
        Σ i : CoupledSliceIdx n, { j : CenterSliceIdx n // i.1.1 ≠ j.1.1 } :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun s ↦ ⟨⟨s.1, s.2.1⟩, s.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hfib : ∀ i : CoupledSliceIdx n,
      Fintype.card { j : CenterSliceIdx n // i.1.1 ≠ j.1.1 } = (n - 4) / 2 := by
    intro i
    let j₀ : CenterSliceIdx n :=
      ⟨⟨i.1.1, by have := i.1.2; obtain ⟨m, rfl⟩ := hn; omega⟩, i.2⟩
    have hcomp : Fintype.card { j : CenterSliceIdx n // i.1.1 ≠ j.1.1 } =
        Fintype.card { j : CenterSliceIdx n // j ≠ j₀ } := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ ?_)
      constructor
      · intro h hij; apply h; exact congrArg (fun x : CenterSliceIdx n ↦ x.1.1) hij.symm
      · intro h hij; apply h; exact Subtype.ext (Fin.ext hij.symm)
    rw [hcomp, Fintype.card_subtype_compl, card_centerSliceIdx, Fintype.card_unique]
    obtain ⟨m, rfl⟩ := hn
    have hi := i.1.2
    have hi' := i.2
    omega
  simp only [h1, hfib, Finset.sum_const, Finset.card_univ,
    card_coupledSliceIdx_even hn h2, smul_eq_mul]
  obtain ⟨m, rfl⟩ := hn
  have hm1 : m + m - 2 = 2 * (m - 1) := by omega
  have hm2 : m + m - 4 = 2 * (m - 2) := by omega
  have hd1 : 2 * (m - 1) / 2 = m - 1 := by omega
  have hd2 : 2 * (m - 2) / 2 = m - 2 := by omega
  rw [hm1, hm2, hd1, hd2]
  have hprod : 2 * (m - 1) * (2 * (m - 2)) = 4 * ((m - 1) * (m - 2)) := by ring
  rw [hprod, Nat.mul_div_cancel_left _ (by decide)]

end RubiksCube

end Papers.arxiv_2112_08602
