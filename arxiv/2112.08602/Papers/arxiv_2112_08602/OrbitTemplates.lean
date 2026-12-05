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

public import Papers.arxiv_2112_08602.Geometry
public import Mathlib.Data.ZMod.Defs

/-!
# Orbit-Level Position Carriers and Size-Independent Turn Templates

This module defines the five size-independent cubie-position and sticker carriers for the orbits of
an $n \times n \times n$ Rubik's Cube ($n \ge 2$):
- `RubiksCube.CornerPos` ($8$ corners) and `RubiksCube.CornerSticker` ($24$ stickers, $\mathbb{Z}_3$
  twist orientation relative to the Front/Back axis),
- `RubiksCube.SingleEdgePos` ($12$ single edges) and `RubiksCube.SingleEdgeSticker` ($24$ stickers,
  checkerboard $\mathbb{Z}_2$ flip orientation),
- `RubiksCube.CoupledEdgePos` ($24$ coupled edges in slice $i$) and `RubiksCube.CoupledEdgeSticker`
  ($48$ stickers, $SO(3)$-invariant cross-product $\mathbb{Z}_2$ orientation),
- `RubiksCube.CenterCornerPos` ($24$ center corners in slice $i$),
- `RubiksCube.CenterEdgePos` ($24$ center edges in chiral orbit $(i, j)$),

together with the size-independent outer, internal-slice, and central-slice permutations on each
orbit template.

## Main declarations

- `RubiksCube.CornerPos`, `RubiksCube.CornerSticker`, `RubiksCube.cornerFaceTurn`,
  `RubiksCube.cornerTwistTemplate`: corner template permutations and corner twist generator.
- `RubiksCube.SingleEdgePos`, `RubiksCube.SingleEdgeSticker`, `RubiksCube.singleEdgeFaceTurn`,
  `RubiksCube.singleEdgeMidTurn`, `RubiksCube.singleEdgeFlipTemplate`: single-edge templates.
- `RubiksCube.CoupledEdgePos`, `RubiksCube.CoupledEdgeSticker`, `RubiksCube.coupledEdgeOuterTurn`,
  `RubiksCube.coupledEdgeSliceTurn`, `RubiksCube.coupledEdgeFlipTemplate`: coupled-edge templates
  and automatic $y_i = 0$ invariance under all slice turns.
- `RubiksCube.CenterCornerPos`, `RubiksCube.centerCornerOuterTurn`,
  `RubiksCube.centerCornerSliceTurn`: center-corner templates.
- `RubiksCube.CenterEdgePos`, `RubiksCube.centerEdgeOuterTurn`, `RubiksCube.centerEdgeFirstTurn`,
  `RubiksCube.centerEdgeSecondTurn`, `RubiksCube.centerEdgeMidTurn`: center-edge templates.

## Source correspondence

Corresponds to Section 3.1 (Theorems
`\ref{thrm:corners_subgroup_all_perms}`–`\ref{thrm:center_edges_subgroup_all_perms}`) of
`arXiv:2112.08602` (v1, 2021-12-15).

## Formalization Notes

None in this template layer.
-/

@[expose] public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Sign Helpers and Linearity of `rotVec` -/

/-- Converts `Bool` to `{+1, -1} ⊂ ℤ` (`true ↦ 1`, `false ↦ -1`). -/
def signOfBool (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp, grind =]
theorem signOfBool_true : signOfBool true = 1 := rfl

@[simp, grind =]
theorem signOfBool_false : signOfBool false = -1 := rfl

@[simp]
theorem signOfBool_sq (b : Bool) : signOfBool b * signOfBool b = 1 := by
  cases b
  all_goals decide

@[simp]
theorem signOfBool_abs (b : Bool) : |signOfBool b| = 1 := by
  cases b
  all_goals decide

theorem signOfBool_ne_zero (b : Bool) : signOfBool b ≠ 0 := by
  cases b
  all_goals decide

@[simp, grind =]
theorem signOfBool_neg (b : Bool) : -signOfBool b = signOfBool (!b) := by
  cases b
  all_goals rfl

/-- Converts a nonzero integer sign to `Bool` (`0 < z`). -/
def boolOfSign (z : ℤ) : Bool :=
  decide (0 < z)

@[simp, grind =]
theorem boolOfSign_signOfBool (b : Bool) : boolOfSign (signOfBool b) = b := by
  cases b
  all_goals decide

theorem signOfBool_boolOfSign {z : ℤ} (hz : z = 1 ∨ z = -1) : signOfBool (boolOfSign z) = z := by
  rcases hz with rfl | rfl
  all_goals decide

/-- Constructs a `Face` from an axis and outward sign boolean. -/
def faceOfAxisBool (a : Axis) (b : Bool) : Face :=
  Face.toAxisBool.symm (a, b)

@[simp, grind =]
theorem faceOfAxisBool_axis (a : Axis) (b : Bool) : (faceOfAxisBool a b).axis = a := by
  cases a
  all_goals cases b
  all_goals rfl

@[simp, grind =]
theorem faceOfAxisBool_sign (a : Axis) (b : Bool) :
    (faceOfAxisBool a b).sign = signOfBool b := by
  cases a
  all_goals cases b
  all_goals rfl

@[simp, grind =]
theorem faceOfAxisBool_self (f : Face) :
    faceOfAxisBool f.axis (boolOfSign f.sign) = f := by
  cases f
  all_goals rfl

theorem rotVec_add (f : Face) (u v : Axis → ℤ) :
    rotVec f (fun a ↦ u a + v a) = fun a ↦ rotVec f u a + rotVec f v a := by
  funext a
  cases f
  all_goals cases a
  all_goals first | rfl | exact neg_add _ _

theorem rotVec_smul (f : Face) (c : ℤ) (v : Axis → ℤ) :
    rotVec f (fun a ↦ c * v a) = fun a ↦ c * rotVec f v a := by
  funext a
  cases f
  all_goals cases a
  all_goals first | rfl | exact (mul_neg c _).symm

theorem rotVec_neg (f : Face) (v : Axis → ℤ) :
    rotVec f (fun a ↦ -v a) = fun a ↦ -rotVec f v a := by
  funext a
  cases f
  all_goals cases a
  all_goals rfl

theorem rotVec_tangentU (f : Face) :
    rotVec f f.tangentU = fun a ↦ -f.tangentV a := by
  funext a
  cases f
  all_goals cases a
  all_goals rfl

theorem rotVec_tangentV (f : Face) :
    rotVec f f.tangentV = f.tangentU := by
  funext a
  cases f
  all_goals cases a
  all_goals rfl

/-! ### Corner Positions, Orientations, and Template Turns -/

/-- The 8 corner cubie positions indexed by `(sx, sy, sz) : Bool × Bool × Bool`. -/
abbrev CornerPos := Bool × Bool × Bool

theorem card_cornerPos : Fintype.card CornerPos = 8 := by
  decide

/-- Unit-cube sign vector `c.vec : Axis → ℤ` in `{±1}^3` of a corner position. -/
def CornerPos.vec (c : CornerPos) : Axis → ℤ
  | .x => signOfBool c.1
  | .y => signOfBool c.2.1
  | .z => signOfBool c.2.2

/-- Chirality sign `sx * sy * sz` of a corner position (`true` iff product is `+1`). -/
def CornerPos.chirality (c : CornerPos) : Bool :=
  Bool.xor c.1 (Bool.xor c.2.1 c.2.2) = false

theorem CornerPos.vec_abs (c : CornerPos) (a : Axis) : |c.vec a| = 1 := by
  cases a
  all_goals simp [CornerPos.vec]

/-- Reconstructs a `CornerPos` from a `{±1}^3` sign vector. -/
def CornerPos.ofVec (v : Axis → ℤ) : CornerPos :=
  (boolOfSign (v .x), boolOfSign (v .y), boolOfSign (v .z))

@[simp, grind =]
theorem CornerPos.ofVec_vec (c : CornerPos) : CornerPos.ofVec c.vec = c := by
  rcases c with ⟨bx, by_, bz⟩
  cases bx
  all_goals cases by_
  all_goals cases bz
  all_goals rfl

/-- The 24 corner sticker slots `CornerPos × ZMod 3`, where `0` is the Front/Back (`z`) face
sticker and `1, 2` follow right-handed clockwise order around the corner. -/
abbrev CornerSticker := CornerPos × ZMod 3

theorem card_cornerSticker : Fintype.card CornerSticker = 24 := by
  decide

/-- Axis of the `(o : ZMod 3)`-th sticker on corner `c`. -/
def CornerPos.stickerAxis (c : CornerPos) (o : ZMod 3) : Axis :=
  match o with
  | 0 => .z
  | 1 => if c.chirality then .x else .y
  | 2 => if c.chirality then .y else .x

/-- Outward face of corner sticker `(c, o)`. -/
def cornerStickerFace (s : CornerSticker) : Face :=
  let a := s.1.stickerAxis s.2
  faceOfAxisBool a (boolOfSign (s.1.vec a))

/-- Orientation index `ZMod 3` of a face `g` among the three stickers at corner `c`. -/
def CornerPos.orientOfAxis (c : CornerPos) (a : Axis) : ZMod 3 :=
  match a with
  | .z => 0
  | .x => if c.chirality then 1 else 2
  | .y => if c.chirality then 2 else 1

@[simp, grind =]
theorem CornerPos.orientOfAxis_stickerAxis (c : CornerPos) (o : ZMod 3) :
    c.orientOfAxis (c.stickerAxis o) = o := by
  rcases c with ⟨bx, by_, bz⟩
  fin_cases o
  all_goals cases bx
  all_goals cases by_
  all_goals cases bz
  all_goals rfl

theorem CornerPos.stickerAxis_orientOfAxis (c : CornerPos) (a : Axis) :
    c.stickerAxis (c.orientOfAxis a) = a := by
  rcases c with ⟨bx, by_, bz⟩
  cases bx
  all_goals cases by_
  all_goals cases bz
  all_goals cases a
  all_goals rfl

/-- Single-step corner sticker rotation on slice `f` with rotation direction `dir`. -/
def cornerStep (f dir : Face) (s : CornerSticker) : CornerSticker :=
  if s.1.vec f.axis = f.sign then
    let c' := CornerPos.ofVec (rotVec dir s.1.vec)
    (c', c'.orientOfAxis (rotFace dir (cornerStickerFace s)).axis)
  else s

/-- Size-independent outer face rotation `f` on `CornerSticker`. -/
def cornerFaceTurn (f : Face) : Equiv.Perm CornerSticker where
  toFun := cornerStep f f
  invFun := cornerStep f f.opp
  left_inv s := by
    rcases s with ⟨⟨bx, by_, bz⟩, o⟩
    cases f
    all_goals cases bx
    all_goals cases by_
    all_goals cases bz
    all_goals fin_cases o
    all_goals rfl
  right_inv s := by
    rcases s with ⟨⟨bx, by_, bz⟩, o⟩
    cases f
    all_goals cases bx
    all_goals cases by_
    all_goals cases bz
    all_goals fin_cases o
    all_goals rfl

theorem cornerFaceTurn_def (f : Face) (s : CornerSticker) :
    cornerFaceTurn f s = cornerStep f f s := rfl

/-- Single-step corner position rotation on slice `f` with rotation direction `dir`. -/
def cornerPosStep (f dir : Face) (c : CornerPos) : CornerPos :=
  if c.vec f.axis = f.sign then CornerPos.ofVec (rotVec dir c.vec) else c

/-- Induced corner permutation on `CornerPos` (`S_8`) for outer face turn `f`. -/
def cornerPosTurn (f : Face) : Equiv.Perm CornerPos where
  toFun := cornerPosStep f f
  invFun := cornerPosStep f f.opp
  left_inv c := by
    rcases c with ⟨bx, by_, bz⟩
    cases f
    all_goals cases bx
    all_goals cases by_
    all_goals cases bz
    all_goals rfl
  right_inv c := by
    rcases c with ⟨bx, by_, bz⟩
    cases f
    all_goals cases bx
    all_goals cases by_
    all_goals cases bz
    all_goals rfl

@[simp, grind =]
theorem cornerFaceTurn_fst (f : Face) (s : CornerSticker) :
    (cornerFaceTurn f s).1 = cornerPosTurn f s.1 := by
  rcases s with ⟨⟨bx, by_, bz⟩, o⟩
  cases f
  all_goals cases bx
  all_goals cases by_
  all_goals cases bz
  all_goals fin_cases o
  all_goals rfl

/-- Pure clockwise twist of a single corner `c₀` by `+1` in `ZMod 3`. -/
def cornerTwistTemplate (c₀ : CornerPos) : Equiv.Perm CornerSticker where
  toFun s := if s.1 = c₀ then (s.1, s.2 + 1) else s
  invFun s := if s.1 = c₀ then (s.1, s.2 - 1) else s
  left_inv s := by
    rcases s with ⟨c, o⟩
    by_cases h : c = c₀
    all_goals simp [h]
  right_inv s := by
    rcases s with ⟨c, o⟩
    by_cases h : c = c₀
    all_goals simp [h]

@[simp, grind =]
theorem cornerTwistTemplate_apply (c₀ : CornerPos) (s : CornerSticker) :
    cornerTwistTemplate c₀ s = if s.1 = c₀ then (s.1, s.2 + 1) else s := rfl

/-! ### Single-Edge Positions, Orientations, and Template Turns -/

/-- The 12 single-edge positions `(a₀, b₁, b₂)`, where `a₀` is the zero-coordinate axis and
`b₁, b₂` are the signs along `a₀.next` and `a₀.prev`. -/
abbrev SingleEdgePos := Axis × Bool × Bool

theorem card_singleEdgePos : Fintype.card SingleEdgePos = 12 := by
  decide

/-- Unit-lattice vector `e.vec : Axis → ℤ` in `{0, ±1}^3` of a single edge position. -/
def SingleEdgePos.vec (e : SingleEdgePos) (a : Axis) : ℤ :=
  if a = e.1 then 0 else if a = e.1.next then signOfBool e.2.1 else signOfBool e.2.2

/-- Reconstructs a `SingleEdgePos` from a `{0, ±1}^3` single-edge vector. -/
def SingleEdgePos.ofVec (v : Axis → ℤ) : SingleEdgePos :=
  if v .x = 0 then (.x, boolOfSign (v .y), boolOfSign (v .z))
  else if v .y = 0 then (.y, boolOfSign (v .z), boolOfSign (v .x))
  else (.z, boolOfSign (v .x), boolOfSign (v .y))

@[simp, grind =]
theorem SingleEdgePos.ofVec_vec (e : SingleEdgePos) : SingleEdgePos.ofVec e.vec = e := by
  rcases e with ⟨a, b₁, b₂⟩
  cases a
  all_goals cases b₁
  all_goals cases b₂
  all_goals rfl

/-- The 24 single-edge sticker slots `SingleEdgePos × ZMod 2`, where `0` is the sticker along
`e.1.next` and `1` is the sticker along `e.1.prev`. -/
abbrev SingleEdgeSticker := SingleEdgePos × ZMod 2

theorem card_singleEdgeSticker : Fintype.card SingleEdgeSticker = 24 := by
  decide

/-- Outward face of single-edge sticker `(e, o)`. -/
def singleEdgeStickerFace (s : SingleEdgeSticker) : Face :=
  match s.2 with
  | 0 => faceOfAxisBool s.1.1.next s.1.2.1
  | 1 => faceOfAxisBool s.1.1.prev s.1.2.2

/-- Orientation index `ZMod 2` of axis `a` on single edge `e`. -/
def SingleEdgePos.orientOfAxis (e : SingleEdgePos) (a : Axis) : ZMod 2 :=
  if a = e.1.next then 0 else 1

@[simp, grind =]
theorem SingleEdgePos.orientOfAxis_face (s : SingleEdgeSticker) :
    s.1.orientOfAxis (singleEdgeStickerFace s).axis = s.2 := by
  rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
  cases a
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals rfl

/-- Single-step single-edge sticker outer face rotation on face `f` with direction `dir`. -/
def singleEdgeFaceStep (f dir : Face) (s : SingleEdgeSticker) : SingleEdgeSticker :=
  if s.1.vec f.axis = f.sign then
    let e' := SingleEdgePos.ofVec (rotVec dir s.1.vec)
    (e', e'.orientOfAxis (rotFace dir (singleEdgeStickerFace s)).axis)
  else s

/-- Size-independent outer face rotation `f` on `SingleEdgeSticker`. -/
def singleEdgeFaceTurn (f : Face) : Equiv.Perm SingleEdgeSticker where
  toFun := singleEdgeFaceStep f f
  invFun := singleEdgeFaceStep f f.opp
  left_inv s := by
    rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
    cases f
    all_goals cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals fin_cases o
    all_goals rfl
  right_inv s := by
    rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
    cases f
    all_goals cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals fin_cases o
    all_goals rfl

theorem singleEdgeFaceTurn_def (f : Face) (s : SingleEdgeSticker) :
    singleEdgeFaceTurn f s = singleEdgeFaceStep f f s := rfl

/-- Single-step single-edge position outer face rotation on face `f` with direction `dir`. -/
def singleEdgeFacePosStep (f dir : Face) (e : SingleEdgePos) : SingleEdgePos :=
  if e.vec f.axis = f.sign then SingleEdgePos.ofVec (rotVec dir e.vec) else e

/-- Induced single-edge permutation on `SingleEdgePos` (`S_12`) for outer face turn `f`. -/
def singleEdgeFacePosTurn (f : Face) : Equiv.Perm SingleEdgePos where
  toFun := singleEdgeFacePosStep f f
  invFun := singleEdgeFacePosStep f f.opp
  left_inv e := by
    rcases e with ⟨a, b₁, b₂⟩
    cases f
    all_goals cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl
  right_inv e := by
    rcases e with ⟨a, b₁, b₂⟩
    cases f
    all_goals cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl

@[simp, grind =]
theorem singleEdgeFaceTurn_fst (f : Face) (s : SingleEdgeSticker) :
    (singleEdgeFaceTurn f s).1 = singleEdgeFacePosTurn f s.1 := by
  rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
  cases f
  all_goals cases a
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals rfl

/-- Single-step single-edge sticker central-slice rotation along `f.axis` with direction `dir`. -/
def singleEdgeMidStep (f dir : Face) (s : SingleEdgeSticker) : SingleEdgeSticker :=
  if s.1.vec f.axis = 0 then
    let e' := SingleEdgePos.ofVec (rotVec dir s.1.vec)
    (e', e'.orientOfAxis (rotFace dir (singleEdgeStickerFace s)).axis)
  else s

/-- Size-independent central-slice rotation (in the direction of `f`) on `SingleEdgeSticker`. -/
def singleEdgeMidTurn (f : Face) : Equiv.Perm SingleEdgeSticker where
  toFun := singleEdgeMidStep f f
  invFun := singleEdgeMidStep f f.opp
  left_inv s := by
    rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
    cases f
    all_goals cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals fin_cases o
    all_goals rfl
  right_inv s := by
    rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
    cases f
    all_goals cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals fin_cases o
    all_goals rfl

theorem singleEdgeMidTurn_def (f : Face) (s : SingleEdgeSticker) :
    singleEdgeMidTurn f s = singleEdgeMidStep f f s := rfl

/-- Single-step single-edge position central-slice rotation along `f.axis` with direction `dir`. -/
def singleEdgeMidPosStep (f dir : Face) (e : SingleEdgePos) : SingleEdgePos :=
  if e.vec f.axis = 0 then SingleEdgePos.ofVec (rotVec dir e.vec) else e

/-- Induced single-edge permutation on `SingleEdgePos` for central-slice turn `f`. -/
def singleEdgeMidPosTurn (f : Face) : Equiv.Perm SingleEdgePos where
  toFun := singleEdgeMidPosStep f f
  invFun := singleEdgeMidPosStep f f.opp
  left_inv e := by
    rcases e with ⟨a, b₁, b₂⟩
    cases f
    all_goals cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl
  right_inv e := by
    rcases e with ⟨a, b₁, b₂⟩
    cases f
    all_goals cases a
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl

@[simp, grind =]
theorem singleEdgeMidTurn_fst (f : Face) (s : SingleEdgeSticker) :
    (singleEdgeMidTurn f s).1 = singleEdgeMidPosTurn f s.1 := by
  rcases s with ⟨⟨a, b₁, b₂⟩, o⟩
  cases f
  all_goals cases a
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals rfl

/-- Pure edge flip swapping the two stickers of single edge `e₀`. -/
def singleEdgeFlipTemplate (e₀ : SingleEdgePos) : Equiv.Perm SingleEdgeSticker where
  toFun s := if s.1 = e₀ then (s.1, s.2 + 1) else s
  invFun s := if s.1 = e₀ then (s.1, s.2 + 1) else s
  left_inv s := by
    rcases s with ⟨e, o⟩
    have h2 : (1 + 1 : ZMod 2) = 0 := rfl
    by_cases h : e = e₀
    · simp only [h, ↓reduceIte, Prod.mk.injEq, true_and]; rw [add_assoc, h2, add_zero]
    · simp [h]
  right_inv s := by
    rcases s with ⟨e, o⟩
    have h2 : (1 + 1 : ZMod 2) = 0 := rfl
    by_cases h : e = e₀
    · simp only [h, ↓reduceIte, Prod.mk.injEq, true_and]; rw [add_assoc, h2, add_zero]
    · simp [h]

@[simp, grind =]
theorem singleEdgeFlipTemplate_apply (e₀ : SingleEdgePos) (s : SingleEdgeSticker) :
    singleEdgeFlipTemplate e₀ s = if s.1 = e₀ then (s.1, s.2 + 1) else s := rfl

/-! ### Coupled-Edge Positions, Orientations, and Template Turns -/

/-- The 24 coupled-edge positions `(a₀, b₀, b₁, b₂)` in an internal slice orbit `i`: `a₀` is the
non-boundary axis, `b₀` is the sign along `a₀`, and `b₁, b₂` are the signs along `a₀.next` and
`a₀.prev`. -/
abbrev CoupledEdgePos := Axis × Bool × Bool × Bool

theorem card_coupledEdgePos : Fintype.card CoupledEdgePos = 24 := by
  decide

/-- Outer boundary unit vector (`±1` on `a₀.next` and `a₀.prev`, `0` on `a₀`) of a coupled edge. -/
def CoupledEdgePos.outerVec (e : CoupledEdgePos) (a : Axis) : ℤ :=
  if a = e.1 then 0 else if a = e.1.next then signOfBool e.2.2.1 else signOfBool e.2.2.2

/-- Inner slice unit vector (`±1` on `a₀`, `0` elsewhere) of a coupled edge. -/
def CoupledEdgePos.innerVec (e : CoupledEdgePos) (a : Axis) : ℤ :=
  if a = e.1 then signOfBool e.2.1 else 0

theorem CoupledEdgePos.innerVec_def (e : CoupledEdgePos) (a : Axis) :
    e.innerVec a = if a = e.1 then signOfBool e.2.1 else 0 := rfl

/-- Reconstructs a `CoupledEdgePos` from its outer and inner unit vectors. -/
def CoupledEdgePos.ofVecs (vOut vIn : Axis → ℤ) : CoupledEdgePos :=
  if vOut .x = 0 then (.x, boolOfSign (vIn .x), boolOfSign (vOut .y), boolOfSign (vOut .z))
  else if vOut .y = 0 then (.y, boolOfSign (vIn .y), boolOfSign (vOut .z), boolOfSign (vOut .x))
  else (.z, boolOfSign (vIn .z), boolOfSign (vOut .x), boolOfSign (vOut .y))

@[simp, grind =]
theorem CoupledEdgePos.ofVecs_vecs (e : CoupledEdgePos) :
    CoupledEdgePos.ofVecs e.outerVec e.innerVec = e := by
  rcases e with ⟨a, b₀, b₁, b₂⟩
  cases a
  all_goals cases b₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals rfl

/-- The 48 coupled-edge sticker slots `CoupledEdgePos × ZMod 2`, where `0` is the $SO(3)$-invariant
positive-chirality orbit sticker and `1` is the negative-chirality orbit sticker. -/
abbrev CoupledEdgeSticker := CoupledEdgePos × ZMod 2

theorem card_coupledEdgeSticker : Fintype.card CoupledEdgeSticker = 48 := by
  decide

/-- Axis of the `0`-orientation (`G`-orbit) sticker on coupled edge `e`. -/
def CoupledEdgePos.zeroAxis (e : CoupledEdgePos) : Axis :=
  if (e.2.1 == (e.2.2.1 == e.2.2.2)) then e.1.next else e.1.prev

/-- Outward face of coupled-edge sticker `(e, o)`. -/
def coupledEdgeStickerFace (s : CoupledEdgeSticker) : Face :=
  match s.2 with
  | 0 =>
    if s.1.2.1 == (s.1.2.2.1 == s.1.2.2.2) then
      faceOfAxisBool s.1.1.next s.1.2.2.1
    else
      faceOfAxisBool s.1.1.prev s.1.2.2.2
  | 1 =>
    if s.1.2.1 == (s.1.2.2.1 == s.1.2.2.2) then
      faceOfAxisBool s.1.1.prev s.1.2.2.2
    else
      faceOfAxisBool s.1.1.next s.1.2.2.1

/-- Orientation index `ZMod 2` of axis `a` on coupled edge `e`. -/
def CoupledEdgePos.orientOfAxis (e : CoupledEdgePos) (a : Axis) : ZMod 2 :=
  if a = e.zeroAxis then 0 else 1

@[simp, grind =]
theorem CoupledEdgePos.orientOfAxis_face (s : CoupledEdgeSticker) :
    s.1.orientOfAxis (coupledEdgeStickerFace s).axis = s.2 := by
  rcases s with ⟨⟨a, b₀, b₁, b₂⟩, o⟩
  cases a
  all_goals cases b₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals rfl

/-- Single-step coupled-edge sticker outer face rotation on face `f` with direction `dir`. -/
def coupledEdgeOuterStep (f dir : Face) (s : CoupledEdgeSticker) : CoupledEdgeSticker :=
  if s.1.outerVec f.axis = f.sign then
    let e' := CoupledEdgePos.ofVecs (rotVec dir s.1.outerVec) (rotVec dir s.1.innerVec)
    (e', e'.orientOfAxis (rotFace dir (coupledEdgeStickerFace s)).axis)
  else s

/-- Size-independent outer face rotation `f` on `CoupledEdgeSticker`. -/
def coupledEdgeOuterTurn (f : Face) : Equiv.Perm CoupledEdgeSticker where
  toFun := coupledEdgeOuterStep f f
  invFun := coupledEdgeOuterStep f f.opp
  left_inv s := by
    rcases s with ⟨⟨a, b₀, b₁, b₂⟩, o⟩
    cases f
    all_goals cases a
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals fin_cases o
    all_goals rfl
  right_inv s := by
    rcases s with ⟨⟨a, b₀, b₁, b₂⟩, o⟩
    cases f
    all_goals cases a
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals fin_cases o
    all_goals rfl

theorem coupledEdgeOuterTurn_def (f : Face) (s : CoupledEdgeSticker) :
    coupledEdgeOuterTurn f s = coupledEdgeOuterStep f f s := rfl

/-- Single-step coupled-edge sticker internal slice rotation on slice `f` with direction `dir`. -/
def coupledEdgeSliceStep (f dir : Face) (s : CoupledEdgeSticker) : CoupledEdgeSticker :=
  if s.1.innerVec f.axis = f.sign then
    let e' := CoupledEdgePos.ofVecs (rotVec dir s.1.outerVec) (rotVec dir s.1.innerVec)
    (e', e'.orientOfAxis (rotFace dir (coupledEdgeStickerFace s)).axis)
  else s

/-- Size-independent internal slice rotation `f_i` (`1 ≤ i < n/2`) on `CoupledEdgeSticker`. -/
def coupledEdgeSliceTurn (f : Face) : Equiv.Perm CoupledEdgeSticker where
  toFun := coupledEdgeSliceStep f f
  invFun := coupledEdgeSliceStep f f.opp
  left_inv s := by
    rcases s with ⟨⟨a, b₀, b₁, b₂⟩, o⟩
    cases f
    all_goals cases a
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals fin_cases o
    all_goals rfl
  right_inv s := by
    rcases s with ⟨⟨a, b₀, b₁, b₂⟩, o⟩
    cases f
    all_goals cases a
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals fin_cases o
    all_goals rfl

theorem coupledEdgeSliceTurn_def (f : Face) (s : CoupledEdgeSticker) :
    coupledEdgeSliceTurn f s = coupledEdgeSliceStep f f s := rfl

/-- Single-step coupled-edge position outer face rotation on face `f` with direction `dir`. -/
def coupledEdgeOuterPosStep (f dir : Face) (e : CoupledEdgePos) : CoupledEdgePos :=
  if e.outerVec f.axis = f.sign then
    CoupledEdgePos.ofVecs (rotVec dir e.outerVec) (rotVec dir e.innerVec)
  else e

/-- Induced permutation on `CoupledEdgePos` (`S_24`) for outer face turn `f`. -/
def coupledEdgeOuterPosTurn (f : Face) : Equiv.Perm CoupledEdgePos where
  toFun := coupledEdgeOuterPosStep f f
  invFun := coupledEdgeOuterPosStep f f.opp
  left_inv e := by
    rcases e with ⟨a, b₀, b₁, b₂⟩
    cases f
    all_goals cases a
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl
  right_inv e := by
    rcases e with ⟨a, b₀, b₁, b₂⟩
    cases f
    all_goals cases a
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl

/-- Single-step coupled-edge position internal slice rotation on slice `f` with direction `dir`. -/
def coupledEdgeSlicePosStep (f dir : Face) (e : CoupledEdgePos) : CoupledEdgePos :=
  if e.innerVec f.axis = f.sign then
    CoupledEdgePos.ofVecs (rotVec dir e.outerVec) (rotVec dir e.innerVec)
  else e

/-- Induced permutation on `CoupledEdgePos` (`S_24`) for internal slice turn `f_i`. -/
def coupledEdgeSlicePosTurn (f : Face) : Equiv.Perm CoupledEdgePos where
  toFun := coupledEdgeSlicePosStep f f
  invFun := coupledEdgeSlicePosStep f f.opp
  left_inv e := by
    rcases e with ⟨a, b₀, b₁, b₂⟩
    cases f
    all_goals cases a
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl
  right_inv e := by
    rcases e with ⟨a, b₀, b₁, b₂⟩
    cases f
    all_goals cases a
    all_goals cases b₀
    all_goals cases b₁
    all_goals cases b₂
    all_goals rfl

@[simp, grind =]
theorem coupledEdgeOuterTurn_fst (f : Face) (s : CoupledEdgeSticker) :
    (coupledEdgeOuterTurn f s).1 = coupledEdgeOuterPosTurn f s.1 := by
  revert f s
  decide

/-- $SO(3)$-invariance of coupled-edge orientation: every outer turn preserves `.2 : ZMod 2`. -/
@[simp, grind =]
theorem coupledEdgeOuterTurn_snd (f : Face) (s : CoupledEdgeSticker) :
    (coupledEdgeOuterTurn f s).2 = s.2 := by
  revert f s
  decide

@[simp, grind =]
theorem coupledEdgeSliceTurn_fst (f : Face) (s : CoupledEdgeSticker) :
    (coupledEdgeSliceTurn f s).1 = coupledEdgeSlicePosTurn f s.1 := by
  revert f s
  decide

/-- $SO(3)$-invariance of coupled-edge orientation: every slice turn preserves `.2 : ZMod 2`. -/
@[simp, grind =]
theorem coupledEdgeSliceTurn_snd (f : Face) (s : CoupledEdgeSticker) :
    (coupledEdgeSliceTurn f s).2 = s.2 := by
  rcases s with ⟨⟨a, b₀, b₁, b₂⟩, o⟩
  cases f
  all_goals cases a
  all_goals cases b₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals rfl

/-- Pure edge flip swapping the two stickers of coupled edge `e₀`. -/
def coupledEdgeFlipTemplate (e₀ : CoupledEdgePos) : Equiv.Perm CoupledEdgeSticker where
  toFun s := if s.1 = e₀ then (s.1, s.2 + 1) else s
  invFun s := if s.1 = e₀ then (s.1, s.2 + 1) else s
  left_inv s := by
    rcases s with ⟨e, o⟩
    have h2 : (1 + 1 : ZMod 2) = 0 := rfl
    by_cases h : e = e₀
    · simp only [h, ↓reduceIte, Prod.mk.injEq, true_and]; rw [add_assoc, h2, add_zero]
    · simp [h]
  right_inv s := by
    rcases s with ⟨e, o⟩
    have h2 : (1 + 1 : ZMod 2) = 0 := rfl
    by_cases h : e = e₀
    · simp only [h, ↓reduceIte, Prod.mk.injEq, true_and]; rw [add_assoc, h2, add_zero]
    · simp [h]

@[simp, grind =]
theorem coupledEdgeFlipTemplate_apply (e₀ : CoupledEdgePos) (s : CoupledEdgeSticker) :
    coupledEdgeFlipTemplate e₀ s = if s.1 = e₀ then (s.1, s.2 + 1) else s := rfl

/-! ### Center-Corner Positions and Template Turns -/

/-- The 24 center-corner sticker positions `(f, q) : Face × Fin 4` in an internal slice orbit
`i`: quadrant `q = 0, 1, 2, 3` encodes `(+U+V), (+U-V), (-U-V), (-U+V)` on face `f`. -/
abbrev CenterCornerPos := Face × Fin 4

theorem card_centerCornerPos : Fintype.card CenterCornerPos = 24 := by
  decide

/-- Outer face normal vector `f.normalVec` of center corner `(f, q)`. -/
def CenterCornerPos.outerVec (p : CenterCornerPos) : Axis → ℤ :=
  p.1.normalVec

theorem CenterCornerPos.outerVec_def (p : CenterCornerPos) :
    p.outerVec = p.1.normalVec := rfl

/-- Inner tangent unit offset vector `(±U ± V)` of center corner `(f, q)`. -/
def CenterCornerPos.innerVec (p : CenterCornerPos) : Axis → ℤ :=
  match p.2 with
  | 0 => fun a ↦ p.1.tangentU a + p.1.tangentV a
  | 1 => fun a ↦ p.1.tangentU a - p.1.tangentV a
  | 2 => fun a ↦ -p.1.tangentU a - p.1.tangentV a
  | 3 => fun a ↦ -p.1.tangentU a + p.1.tangentV a

/-- Quadrant `Fin 4` on face `f` recovered from signs of `(u, v)`. -/
def centerCornerQuadOfSigns (u v : ℤ) : Fin 4 :=
  if 0 < u then (if 0 < v then 0 else 1) else (if 0 < v then 3 else 2)

/-- Reconstructs a `CenterCornerPos` from outer normal `vOut` and inner offset `vIn`. -/
def CenterCornerPos.ofVecs (vOut vIn : Axis → ℤ) : CenterCornerPos :=
  let f :=
    if vOut .z = 1 then .F else if vOut .z = -1 then .B
    else if vOut .x = 1 then .R else if vOut .x = -1 then .L
    else if vOut .y = 1 then .U else .D
  (f, centerCornerQuadOfSigns (Face.dot vIn f.tangentU) (Face.dot vIn f.tangentV))

@[simp, grind =]
theorem CenterCornerPos.ofVecs_vecs (p : CenterCornerPos) :
    CenterCornerPos.ofVecs p.outerVec p.innerVec = p := by
  rcases p with ⟨f, q⟩
  cases f
  all_goals fin_cases q
  all_goals rfl

/-- Single-step center-corner outer face rotation on face `f` with direction `dir`. -/
def centerCornerOuterStep (f dir : Face) (p : CenterCornerPos) : CenterCornerPos :=
  if p.outerVec f.axis = f.sign then
    CenterCornerPos.ofVecs (rotVec dir p.outerVec) (rotVec dir p.innerVec)
  else p

/-- Size-independent outer face rotation `f` on `CenterCornerPos`. -/
def centerCornerOuterTurn (f : Face) : Equiv.Perm CenterCornerPos where
  toFun := centerCornerOuterStep f f
  invFun := centerCornerOuterStep f f.opp
  left_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl
  right_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl

theorem centerCornerOuterTurn_def (f : Face) (p : CenterCornerPos) :
    centerCornerOuterTurn f p = centerCornerOuterStep f f p := rfl

/-- Single-step center-corner internal slice rotation on slice `f` with direction `dir`. -/
def centerCornerSliceStep (f dir : Face) (p : CenterCornerPos) : CenterCornerPos :=
  if p.outerVec f.axis = 0 ∧ p.innerVec f.axis = f.sign then
    CenterCornerPos.ofVecs (rotVec dir p.outerVec) (rotVec dir p.innerVec)
  else p

/-- Size-independent internal slice rotation `f_i` (`1 ≤ i < n/2`) on `CenterCornerPos`. -/
def centerCornerSliceTurn (f : Face) : Equiv.Perm CenterCornerPos where
  toFun := centerCornerSliceStep f f
  invFun := centerCornerSliceStep f f.opp
  left_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl
  right_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl

theorem centerCornerSliceTurn_def (f : Face) (p : CenterCornerPos) :
    centerCornerSliceTurn f p = centerCornerSliceStep f f p := rfl

/-! ### Center-Edge Positions and Template Turns -/

/-- The 24 center-edge sticker positions `(f, q) : Face × Fin 4` in chiral orbit `(i, j)`:
`q = 0, 1, 2, 3` encodes `(d_i U + d_j V), (-d_i V + d_j U), (-d_i U - d_j V), (d_i V - d_j U)`
on face `f`. -/
abbrev CenterEdgePos := Face × Fin 4

theorem card_centerEdgePos : Fintype.card CenterEdgePos = 24 := by
  decide

/-- Outer face normal vector `f.normalVec` of center edge `(f, q)`. -/
def CenterEdgePos.outerVec (p : CenterEdgePos) : Axis → ℤ :=
  p.1.normalVec

theorem CenterEdgePos.outerVec_def (p : CenterEdgePos) :
    p.outerVec = p.1.normalVec := rfl

/-- Unit coordinate direction vector of the `i`-displacement of center edge `(f, q)`. -/
def CenterEdgePos.firstVec (p : CenterEdgePos) : Axis → ℤ :=
  match p.2 with
  | 0 => p.1.tangentU
  | 1 => fun a ↦ -p.1.tangentV a
  | 2 => fun a ↦ -p.1.tangentU a
  | 3 => p.1.tangentV

/-- Unit coordinate direction vector of the `j`-displacement of center edge `(f, q)`. -/
def CenterEdgePos.secondVec (p : CenterEdgePos) : Axis → ℤ :=
  match p.2 with
  | 0 => p.1.tangentV
  | 1 => p.1.tangentU
  | 2 => fun a ↦ -p.1.tangentV a
  | 3 => fun a ↦ -p.1.tangentU a

/-- Reconstructs a `CenterEdgePos` from `(vOut, vFirst)`. -/
def CenterEdgePos.ofVecs (vOut vFirst : Axis → ℤ) : CenterEdgePos :=
  let f :=
    if vOut .z = 1 then .F else if vOut .z = -1 then .B
    else if vOut .x = 1 then .R else if vOut .x = -1 then .L
    else if vOut .y = 1 then .U else .D
  let du := Face.dot vFirst f.tangentU
  let dv := Face.dot vFirst f.tangentV
  let q : Fin 4 :=
    if du = 1 then 0 else if dv = -1 then 1 else if du = -1 then 2 else 3
  (f, q)

@[simp, grind =]
theorem CenterEdgePos.ofVecs_vecs (p : CenterEdgePos) :
    CenterEdgePos.ofVecs p.outerVec p.firstVec = p := by
  rcases p with ⟨f, q⟩
  cases f
  all_goals fin_cases q
  all_goals rfl

/-- Single-step center-edge outer face rotation on face `f` with direction `dir`. -/
def centerEdgeOuterStep (f dir : Face) (p : CenterEdgePos) : CenterEdgePos :=
  if p.outerVec f.axis = f.sign then
    CenterEdgePos.ofVecs (rotVec dir p.outerVec) (rotVec dir p.firstVec)
  else p

/-- Size-independent outer face rotation `f` on `CenterEdgePos`. -/
def centerEdgeOuterTurn (f : Face) : Equiv.Perm CenterEdgePos where
  toFun := centerEdgeOuterStep f f
  invFun := centerEdgeOuterStep f f.opp
  left_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl
  right_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl

theorem centerEdgeOuterTurn_def (f : Face) (p : CenterEdgePos) :
    centerEdgeOuterTurn f p = centerEdgeOuterStep f f p := rfl

/-- Single-step center-edge `i`-slice rotation on slice `f` with direction `dir`. -/
def centerEdgeFirstStep (f dir : Face) (p : CenterEdgePos) : CenterEdgePos :=
  if p.firstVec f.axis = f.sign then
    CenterEdgePos.ofVecs (rotVec dir p.outerVec) (rotVec dir p.firstVec)
  else p

/-- Size-independent `i`-slice rotation `f_i` on `CenterEdgePos`. -/
def centerEdgeFirstTurn (f : Face) : Equiv.Perm CenterEdgePos where
  toFun := centerEdgeFirstStep f f
  invFun := centerEdgeFirstStep f f.opp
  left_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl
  right_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl

theorem centerEdgeFirstTurn_def (f : Face) (p : CenterEdgePos) :
    centerEdgeFirstTurn f p = centerEdgeFirstStep f f p := rfl

/-- Single-step center-edge non-central `j`-slice rotation on slice `f` with direction `dir`. -/
def centerEdgeSecondStep (f dir : Face) (p : CenterEdgePos) : CenterEdgePos :=
  if p.secondVec f.axis = f.sign then
    CenterEdgePos.ofVecs (rotVec dir p.outerVec) (rotVec dir p.firstVec)
  else p

/-- Size-independent non-central `j`-slice rotation `f_j` (`j < n/2`) on `CenterEdgePos`. -/
def centerEdgeSecondTurn (f : Face) : Equiv.Perm CenterEdgePos where
  toFun := centerEdgeSecondStep f f
  invFun := centerEdgeSecondStep f f.opp
  left_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl
  right_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl

theorem centerEdgeSecondTurn_def (f : Face) (p : CenterEdgePos) :
    centerEdgeSecondTurn f p = centerEdgeSecondStep f f p := rfl

/-- Single-step center-edge central `j`-slice rotation along `f.axis` with direction `dir`. -/
def centerEdgeMidStep (f dir : Face) (p : CenterEdgePos) : CenterEdgePos :=
  if p.outerVec f.axis = 0 ∧ p.firstVec f.axis = 0 then
    CenterEdgePos.ofVecs (rotVec dir p.outerVec) (rotVec dir p.firstVec)
  else p

/-- Size-independent central `j`-slice rotation (`j = n/2`, `Odd n`) on `CenterEdgePos`. -/
def centerEdgeMidTurn (f : Face) : Equiv.Perm CenterEdgePos where
  toFun := centerEdgeMidStep f f
  invFun := centerEdgeMidStep f f.opp
  left_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl
  right_inv p := by
    rcases p with ⟨g, q⟩
    cases f
    all_goals cases g
    all_goals fin_cases q
    all_goals rfl

theorem centerEdgeMidTurn_def (f : Face) (p : CenterEdgePos) :
    centerEdgeMidTurn f p = centerEdgeMidStep f f p := rfl

end RubiksCube

end Papers.arxiv_2112_08602
