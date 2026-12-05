module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koshiro Yamaguchi, Hiromi Yasuda, Kosei
   Tsujikawa, Takahiro Kunimine, and Jinkyu Yang, "Graph-theoretic estimation of reconfigurability
   in origami-based metamaterials", arXiv:2107.05139 (v1), https://arxiv.org/abs/2107.05139.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Rigid Euclidean Geometry and Phase Symmetry of Tachi–Miura Polyhedron Unit Cells

This module formalizes the rigid-foldable Euclidean geometry and crease-phase algebra of a single
Tachi–Miura Polyhedron (TMP) bellows unit cell in an origami-based mechanical metamaterial.

A TMP unit cell is determined by five geometric parameters (`TMPParams`): inclined Miura crease
length $l > 0$, horizontal crease length $m > 2l$, facet strip width $d > 0$, acute Miura sector
angle $\alpha \in (0, \pi / 2)$, and cross-sectional deployment angle $\theta_0 \in (0, \pi)$.
Each cell admits four rigid-foldable states (`CellPhase`): the reentrant bellows phase (`tmp`),
the right-parallelepiped origami tube (`otPlus`, blue creases folded flat), the
left-parallelepiped origami tube (`otMinus`, green creases folded flat), and the zero-volume flat
phase (`defect`, both crease families folded flat). Independent binary flipping of the blue and
green crease families induces a regular (sharply transitive) Klein four-group action on
`CellPhase`.

In 2D cross-section (`EuclideanSpace ℝ (Fin 2)`) and 3D mid-depth extrusion
(`EuclideanSpace ℝ (Fin 3)`), each cell exposes six major boundary faces (`FaceIdx := Fin 6`)
whose edge lengths (`m` on top/bottom faces, `l` on the four lateral faces) remain invariant
across all four phases. We prove the holonomy linear independence theorem characterizing when the
sum of green and blue edge differences vanishes, establish explicit midpoint and center identities
together with the isometric 3D-to-2D squared-distance reduction, and connect the cell height,
reentrant waist width, shoelace/trapezoid cross-sectional area, and 3D volume directly to the
deployed polygon geometry.

## Main declarations

* `Papers.arxiv_2107_05139.TMPParams`: Geometric parameter bundle $(l, m, d, \alpha, \theta_0)$
  with positivity and non-self-intersection bounds ($2l < m$), derived trigonometric inequalities,
  extrusion depth `TMPParams.depthThickness`, and concrete witness `standardTMPParams`.
* `Papers.arxiv_2107_05139.CellPhase`: The four rigid-foldable unit-cell phases (`tmp`, `otPlus`,
  `otMinus`, `defect`), crease-openness projections (`CellPhase.blueOpen`, `CellPhase.greenOpen`),
  constructor `CellPhase.ofCreases`, equivalence `CellPhase.equivCreasePair`, folding angles
  (`CellPhase.blueAngle`, `CellPhase.greenAngle`), and Klein four-group crease-flipping action
  (`CellPhase.flipCreases`, `CellPhase.flipCreasesEquiv`, `CellPhase.exists_flipCreases_eq`).
* `Papers.arxiv_2107_05139.FaceIdx`: The six major unit-cell faces (`Fin 6`) with named indices
  `faceTop`, `faceUpperRight`, `faceLowerRight`, `faceBottom`, `faceLowerLeft`, `faceUpperLeft`.
* `Papers.arxiv_2107_05139.horizVec`, `Papers.arxiv_2107_05139.greenVec`,
  `Papers.arxiv_2107_05139.blueVec`: Cross-sectional edge vectors in `EuclideanSpace ℝ (Fin 2)`
  with phase-invariant Euclidean norms (`norm_horizVec`, `norm_greenVec`, `norm_blueVec`) and
  holonomy linear independence (`greenVec_sub_add_blueVec_sub_eq_zero_iff`,
  `half_smul_greenVec_sub_add_blueVec_sub_eq_zero_iff`).
* `Papers.arxiv_2107_05139.faceStart`, `Papers.arxiv_2107_05139.faceDirVec`,
  `Papers.arxiv_2107_05139.faceEnd`, `Papers.arxiv_2107_05139.faceMidpoint`,
  `Papers.arxiv_2107_05139.cellCenter2D`, `Papers.arxiv_2107_05139.faceMidpoint3D`: 2D and 3D
  face geometry and isometric squared-distance identity `dist_sq_faceMidpoint3D_eq`.
* `Papers.arxiv_2107_05139.cellHeight`, `Papers.arxiv_2107_05139.waistWidth`,
  `Papers.arxiv_2107_05139.cellCrossArea`, `Papers.arxiv_2107_05139.shoelaceArea`,
  `Papers.arxiv_2107_05139.cellVolume`: Cell height, reentrant waist narrowing (`waistWidth_pos`,
  `waistWidth_lt_m`), polygon shoelace/trapezoid cross-sectional area (`shoelaceArea_cellPolygon`,
  `cellCrossArea_tmp_eq_trapezoids`), and 3D volume characterization (`cellVolume_nonneg`,
  `cellVolume_eq_zero_iff`, `cellVolume_pos_iff`, `cellVolume_otPlus_eq_otMinus`).

## Source correspondence

* `main.tex`, Sections 1 (``) and 2.1 ("TMP
  tessellation and its transformation"), and Figures 1 (``) and 3
  (``) in `arXiv:2107.05139v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_05139

/-! ### 1. Geometric parameters of a TMP unit cell -/

/-- Geometric design and deployment parameters $(l, m, d, \alpha, \theta_0)$ of a single
Tachi–Miura Polyhedron (TMP) unit cell, subject to $0 < l$, $2l < m$ (preventing waist
self-intersection when folded), $0 < d$, $\alpha \in (0, \pi / 2)$, and
$\theta_0 \in (0, \pi)$. -/
@[ext]
structure TMPParams where
  /-- Length of each inclined lateral crease segment (green and blue facets). -/
  l : ℝ
  /-- Length of the horizontal top and bottom crease segments, strictly exceeding $2l$. -/
  m : ℝ
  /-- Facet strip width along the Miura crease direction. -/
  d : ℝ
  /-- Acute Miura parallelogram sector angle in $(0, \pi / 2)$. -/
  α : ℝ
  /-- Cross-sectional deployment inclination angle in $(0, \pi)$ for open creases. -/
  θ₀ : ℝ
  /-- Positivity of the inclined facet length $l$. -/
  l_pos : 0 < l
  /-- Strict waist-clearance inequality $2l < m$ preventing self-intersection in flat/TMP states. -/
  two_mul_l_lt_m : 2 * l < m
  /-- Positivity of the strip width $d$. -/
  d_pos : 0 < d
  /-- Positivity of the acute facet angle $\alpha$. -/
  α_pos : 0 < α
  /-- Upper bound $\alpha < \pi / 2$ on the acute facet angle. -/
  α_lt_pi_div_two : α < Real.pi / 2
  /-- Positivity of the open-crease deployment angle $\theta_0$. -/
  θ₀_pos : 0 < θ₀
  /-- Upper bound $\theta_0 < \pi$ on the open-crease deployment angle. -/
  θ₀_lt_pi : θ₀ < Real.pi

namespace TMPParams

/-- The horizontal facet length $m$ of a TMP unit cell is strictly positive. -/
theorem m_pos (P : TMPParams) : 0 < P.m := by
  have hl := P.l_pos
  have hlm := P.two_mul_l_lt_m
  linarith

/-- The inclined facet length $l$ is strictly smaller than the horizontal facet length $m$. -/
theorem l_lt_m (P : TMPParams) : P.l < P.m := by
  have hl := P.l_pos
  have hlm := P.two_mul_l_lt_m
  linarith

/-- The net base width $m - l$ of an origami tube (`OT+` or `OT-`) is strictly positive. -/
theorem m_sub_l_pos (P : TMPParams) : 0 < P.m - P.l :=
  sub_pos.mpr P.l_lt_m

/-- The sine of the acute Miura sector angle $\alpha \in (0, \pi / 2)$ is strictly positive. -/
theorem sin_α_pos (P : TMPParams) : 0 < Real.sin P.α :=
  Real.sin_pos_of_pos_of_lt_pi P.α_pos (by linarith [P.α_lt_pi_div_two, Real.pi_pos])

/-- The sine of the deployment angle $\theta_0 \in (0, \pi)$ is strictly positive. -/
theorem sin_θ₀_pos (P : TMPParams) : 0 < Real.sin P.θ₀ :=
  Real.sin_pos_of_pos_of_lt_pi P.θ₀_pos P.θ₀_lt_pi

/-- For $\theta_0 \in (0, \pi)$, $\cos \theta_0 < 1$ so $1 - \cos \theta_0 > 0$. -/
theorem one_sub_cos_θ₀_pos (P : TMPParams) : 0 < 1 - Real.cos P.θ₀ := by
  have hcos : Real.cos P.θ₀ < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨P.θ₀_pos.le, P.θ₀_lt_pi.le⟩ P.θ₀_pos
  rw [Real.cos_zero] at hcos
  linarith

/-- Out-of-plane extrusion thickness $d \sin \alpha$ of a TMP unit cell along the $y$-axis. -/
noncomputable def depthThickness (P : TMPParams) : ℝ :=
  P.d * Real.sin P.α

/-- Unfolding formula for `TMPParams.depthThickness`. -/
theorem depthThickness_def (P : TMPParams) : P.depthThickness = P.d * Real.sin P.α :=
  rfl

/-- The out-of-plane extrusion thickness $d \sin \alpha$ is strictly positive. -/
theorem depthThickness_pos (P : TMPParams) : 0 < P.depthThickness :=
  mul_pos P.d_pos P.sin_α_pos

/-- The inclined facet length $l$ is nonzero. -/
theorem l_ne_zero (P : TMPParams) : P.l ≠ 0 :=
  P.l_pos.ne'

/-- The out-of-plane extrusion thickness is nonzero. -/
theorem depthThickness_ne_zero (P : TMPParams) : P.depthThickness ≠ 0 :=
  P.depthThickness_pos.ne'

/-- The factor $m - l \cos \theta_0$ appearing in the TMP cross-sectional area is positive. -/
theorem m_sub_l_mul_cos_θ₀_pos (P : TMPParams) : 0 < P.m - P.l * Real.cos P.θ₀ := by
  have hcos : Real.cos P.θ₀ ≤ 1 := Real.cos_le_one P.θ₀
  have hmul : P.l * Real.cos P.θ₀ ≤ P.l * 1 :=
    mul_le_mul_of_nonneg_left hcos P.l_pos.le
  linarith [P.l_lt_m]

end TMPParams

/-- Concrete non-degenerate TMP parameter witness $(l, m, d, \alpha, \theta_0) =
(1, 3, 1, \pi / 3, \pi / 3)$. -/
noncomputable def standardTMPParams : TMPParams where
  l := 1
  m := 3
  d := 1
  α := Real.pi / 3
  θ₀ := Real.pi / 3
  l_pos := by norm_num
  two_mul_l_lt_m := by norm_num
  d_pos := by norm_num
  α_pos := by linarith [Real.pi_pos]
  α_lt_pi_div_two := by linarith [Real.pi_pos]
  θ₀_pos := by linarith [Real.pi_pos]
  θ₀_lt_pi := by linarith [Real.pi_pos]

@[simp] theorem standardTMPParams_l : standardTMPParams.l = 1 := rfl
@[simp] theorem standardTMPParams_m : standardTMPParams.m = 3 := rfl
@[simp] theorem standardTMPParams_d : standardTMPParams.d = 1 := rfl
@[simp] theorem standardTMPParams_α : standardTMPParams.α = Real.pi / 3 := rfl
@[simp] theorem standardTMPParams_θ₀ : standardTMPParams.θ₀ = Real.pi / 3 := rfl

/-- Canonical `Inhabited` instance on `TMPParams` witnessed by `standardTMPParams`. -/
noncomputable instance instInhabitedTMPParams : Inhabited TMPParams :=
  ⟨standardTMPParams⟩

/-! ### 2. Four reconfigurable unit-cell phases and Klein-four crease symmetry -/

/-- The four rigid-foldable reconfigurable states (phases) of a single TMP unit cell:
`tmp` (both blue and green creases open), `otPlus` (blue creases folded flat, right-leaning tube),
`otMinus` (green creases folded flat, left-leaning tube), and `defect` (flat zero-volume state with
both blue and green creases folded flat). -/
inductive CellPhase
  /-- Reentrant bellows Tachi–Miura Polyhedron state with both blue and green creases open. -/
  | tmp
  /-- Origami tube plus (`OT+`), right-parallelepiped tube with blue creases folded flat. -/
  | otPlus
  /-- Origami tube minus (`OT-`), left-parallelepiped tube with green creases folded flat. -/
  | otMinus
  /-- Flat zero-volume defect state with both blue and green creases folded flat. -/
  | defect
  deriving DecidableEq, Repr

/-- Default `Inhabited` witness on `CellPhase` (`CellPhase.tmp`). -/
instance instInhabitedCellPhase : Inhabited CellPhase :=
  ⟨.tmp⟩

/-- Explicit `Fintype` enumeration of the four TMP unit-cell phases. -/
instance instFintypeCellPhase : Fintype CellPhase where
  elems := {.tmp, .otPlus, .otMinus, .defect}
  complete s := by cases s <;> simp

/-- A TMP unit cell has exactly four rigid-foldable phases. -/
@[simp]
theorem card_cellPhase : Fintype.card CellPhase = 4 := by
  decide

namespace CellPhase

/-- Whether the blue crease family of the unit cell is deployed open (`true`) rather than folded
flat (`false`). Folding the blue creases flat produces `otPlus` or `defect`. -/
def blueOpen : CellPhase → Bool
  | .tmp => true
  | .otPlus => false
  | .otMinus => true
  | .defect => false

/-- Whether the green crease family of the unit cell is deployed open (`true`) rather than folded
flat (`false`). Folding the green creases flat produces `otMinus` or `defect`. -/
def greenOpen : CellPhase → Bool
  | .tmp => true
  | .otPlus => true
  | .otMinus => false
  | .defect => false

/-- Reconstructs a unit-cell phase from the openness flags `(b, g)` of its blue and green crease
families. -/
def ofCreases (b g : Bool) : CellPhase :=
  match b, g with
  | true, true => .tmp
  | false, true => .otPlus
  | true, false => .otMinus
  | false, false => .defect

@[simp] theorem blueOpen_tmp : tmp.blueOpen = true := rfl
@[simp] theorem blueOpen_otPlus : otPlus.blueOpen = false := rfl
@[simp] theorem blueOpen_otMinus : otMinus.blueOpen = true := rfl
@[simp] theorem blueOpen_defect : defect.blueOpen = false := rfl

@[simp] theorem greenOpen_tmp : tmp.greenOpen = true := rfl
@[simp] theorem greenOpen_otPlus : otPlus.greenOpen = true := rfl
@[simp] theorem greenOpen_otMinus : otMinus.greenOpen = false := rfl
@[simp] theorem greenOpen_defect : defect.greenOpen = false := rfl

@[simp] theorem ofCreases_true_true : ofCreases true true = .tmp := rfl
@[simp] theorem ofCreases_false_true : ofCreases false true = .otPlus := rfl
@[simp] theorem ofCreases_true_false : ofCreases true false = .otMinus := rfl
@[simp] theorem ofCreases_false_false : ofCreases false false = .defect := rfl

/-- Every unit-cell phase is uniquely determined by its blue and green crease openness flags. -/
@[simp]
theorem ofCreases_blueOpen_greenOpen (s : CellPhase) :
    ofCreases s.blueOpen s.greenOpen = s := by
  cases s <;> rfl

/-- The blue crease openness of `ofCreases b g` is `b`. -/
@[simp]
theorem blueOpen_ofCreases (b g : Bool) : (ofCreases b g).blueOpen = b := by
  cases b <;> cases g <;> rfl

/-- The green crease openness of `ofCreases b g` is `g`. -/
@[simp]
theorem greenOpen_ofCreases (b g : Bool) : (ofCreases b g).greenOpen = g := by
  cases b <;> cases g <;> rfl

/-- Extensionality of `CellPhase` with respect to its blue and green crease flags. -/
theorem ext_creases {s₁ s₂ : CellPhase}
    (hb : s₁.blueOpen = s₂.blueOpen) (hg : s₁.greenOpen = s₂.greenOpen) : s₁ = s₂ := by
  rw [← ofCreases_blueOpen_greenOpen s₁, ← ofCreases_blueOpen_greenOpen s₂, hb, hg]

/-- Two unit-cell phases are equal if and only if they have the same blue and green openness. -/
theorem eq_iff_blueOpen_and_greenOpen (s₁ s₂ : CellPhase) :
    s₁ = s₂ ↔ s₁.blueOpen = s₂.blueOpen ∧ s₁.greenOpen = s₂.greenOpen :=
  ⟨fun h ↦ ⟨h ▸ rfl, h ▸ rfl⟩, fun ⟨hb, hg⟩ ↦ ext_creases hb hg⟩

/-- Canonical bijection between the four unit-cell phases and the pair of Boolean crease-openness
flags `(blueOpen, greenOpen)`. -/
def equivCreasePair : CellPhase ≃ Bool × Bool where
  toFun s := (s.blueOpen, s.greenOpen)
  invFun p := ofCreases p.1 p.2
  left_inv := ofCreases_blueOpen_greenOpen
  right_inv := fun ⟨b, g⟩ ↦ by simp

@[simp] theorem equivCreasePair_apply (s : CellPhase) :
    equivCreasePair s = (s.blueOpen, s.greenOpen) := rfl
@[simp] theorem equivCreasePair_symm_apply (p : Bool × Bool) :
    equivCreasePair.symm p = ofCreases p.1 p.2 := rfl

/-- Cross-sectional folding inclination angle of the blue creases in phase `s`: equal to
$\theta_0$ when the blue creases are open and $0$ when folded flat. -/
noncomputable def blueAngle (P : TMPParams) (s : CellPhase) : ℝ :=
  if s.blueOpen then P.θ₀ else 0

/-- Cross-sectional folding inclination angle of the green creases in phase `s`: equal to
$\theta_0$ when the green creases are open and $0$ when folded flat. -/
noncomputable def greenAngle (P : TMPParams) (s : CellPhase) : ℝ :=
  if s.greenOpen then P.θ₀ else 0

/-- Unfolding formula for `CellPhase.blueAngle`. -/
theorem blueAngle_def (P : TMPParams) (s : CellPhase) :
    blueAngle P s = if s.blueOpen then P.θ₀ else 0 := rfl

/-- Unfolding formula for `CellPhase.greenAngle`. -/
theorem greenAngle_def (P : TMPParams) (s : CellPhase) :
    greenAngle P s = if s.greenOpen then P.θ₀ else 0 := rfl

@[simp] theorem blueAngle_tmp (P : TMPParams) : blueAngle P .tmp = P.θ₀ := rfl
@[simp] theorem blueAngle_otPlus (P : TMPParams) : blueAngle P .otPlus = 0 := rfl
@[simp] theorem blueAngle_otMinus (P : TMPParams) : blueAngle P .otMinus = P.θ₀ := rfl
@[simp] theorem blueAngle_defect (P : TMPParams) : blueAngle P .defect = 0 := rfl

@[simp] theorem greenAngle_tmp (P : TMPParams) : greenAngle P .tmp = P.θ₀ := rfl
@[simp] theorem greenAngle_otPlus (P : TMPParams) : greenAngle P .otPlus = P.θ₀ := rfl
@[simp] theorem greenAngle_otMinus (P : TMPParams) : greenAngle P .otMinus = 0 := rfl
@[simp] theorem greenAngle_defect (P : TMPParams) : greenAngle P .defect = 0 := rfl

/-- The blue folding angle vanishes if and only if the blue creases are folded flat. -/
@[simp]
theorem blueAngle_eq_zero_iff (P : TMPParams) (s : CellPhase) :
    blueAngle P s = 0 ↔ ¬ s.blueOpen := by
  cases s <;> simp [P.θ₀_pos.ne']

/-- The blue folding angle vanishes precisely in the `otPlus` and `defect` phases. -/
theorem blueAngle_eq_zero_iff_or (P : TMPParams) (s : CellPhase) :
    blueAngle P s = 0 ↔ s = .otPlus ∨ s = .defect := by
  cases s <;> simp [P.θ₀_pos.ne']

/-- The green folding angle vanishes if and only if the green creases are folded flat. -/
@[simp]
theorem greenAngle_eq_zero_iff (P : TMPParams) (s : CellPhase) :
    greenAngle P s = 0 ↔ ¬ s.greenOpen := by
  cases s <;> simp [P.θ₀_pos.ne']

/-- The green folding angle vanishes precisely in the `otMinus` and `defect` phases. -/
theorem greenAngle_eq_zero_iff_or (P : TMPParams) (s : CellPhase) :
    greenAngle P s = 0 ↔ s = .otMinus ∨ s = .defect := by
  cases s <;> simp [P.θ₀_pos.ne']

/-- Klein four-group action on `CellPhase` that toggles the blue crease openness when `fb = true`
and toggles the green crease openness when `fg = true`. -/
def flipCreases (fb fg : Bool) (s : CellPhase) : CellPhase :=
  ofCreases (bne fb s.blueOpen) (bne fg s.greenOpen)

/-- Unfolding formula for `CellPhase.flipCreases`. -/
theorem flipCreases_def (fb fg : Bool) (s : CellPhase) :
    flipCreases fb fg s = ofCreases (bne fb s.blueOpen) (bne fg s.greenOpen) := rfl

@[simp] theorem blueOpen_flipCreases (fb fg : Bool) (s : CellPhase) :
    (flipCreases fb fg s).blueOpen = bne fb s.blueOpen := by simp [flipCreases]
@[simp] theorem greenOpen_flipCreases (fb fg : Bool) (s : CellPhase) :
    (flipCreases fb fg s).greenOpen = bne fg s.greenOpen := by simp [flipCreases]
@[simp] theorem flipCreases_false_false (s : CellPhase) : flipCreases false false s = s := by
  cases s <;> rfl

/-- Composition law for the Klein four-group crease-flipping action. -/
theorem flipCreases_flipCreases (fb₁ fg₁ fb₂ fg₂ : Bool) (s : CellPhase) :
    flipCreases fb₁ fg₁ (flipCreases fb₂ fg₂ s) =
      flipCreases (bne fb₁ fb₂) (bne fg₁ fg₂) s := by
  cases fb₁ <;> cases fg₁ <;> cases fb₂ <;> cases fg₂ <;> cases s <;> rfl

/-- Every crease-flipping transformation `flipCreases fb fg` is an involution. -/
@[simp]
theorem flipCreases_involutive (fb fg : Bool) (s : CellPhase) :
    flipCreases fb fg (flipCreases fb fg s) = s := by
  cases fb <;> cases fg <;> cases s <;> rfl

/-- Crease-flipping operations commute with one another. -/
theorem flipCreases_comm (fb₁ fg₁ fb₂ fg₂ : Bool) (s : CellPhase) :
    flipCreases fb₁ fg₁ (flipCreases fb₂ fg₂ s) =
      flipCreases fb₂ fg₂ (flipCreases fb₁ fg₁ s) := by
  cases fb₁ <;> cases fg₁ <;> cases fb₂ <;> cases fg₂ <;> cases s <;> rfl

/-- Self-inverse permutation of `CellPhase` induced by toggling creases according to `(fb, fg)`. -/
def flipCreasesEquiv (fb fg : Bool) : CellPhase ≃ CellPhase where
  toFun := flipCreases fb fg
  invFun := flipCreases fb fg
  left_inv := flipCreases_involutive fb fg
  right_inv := flipCreases_involutive fb fg

@[simp] theorem flipCreasesEquiv_apply (fb fg : Bool) (s : CellPhase) :
    flipCreasesEquiv fb fg s = flipCreases fb fg s := rfl
@[simp] theorem flipCreasesEquiv_symm (fb fg : Bool) :
    (flipCreasesEquiv fb fg).symm = flipCreasesEquiv fb fg := rfl

/-- Explicit Klein-four crease-flip sending `s₁` to `s₂`. -/
@[simp] theorem flipCreases_bne (s₁ s₂ : CellPhase) :
    flipCreases (bne s₁.blueOpen s₂.blueOpen) (bne s₁.greenOpen s₂.greenOpen) s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> rfl

/-- Sharp transitivity characterization: a crease-flip `(fb, fg)` sends `s₁` to `s₂` if and only if
`fb` and `fg` are the componentwise Boolean differences of their crease flags. -/
theorem flipCreases_eq_iff (fb fg : Bool) (s₁ s₂ : CellPhase) :
    flipCreases fb fg s₁ = s₂ ↔
      fb = bne s₁.blueOpen s₂.blueOpen ∧ fg = bne s₁.greenOpen s₂.greenOpen := by
  cases fb <;> cases fg <;> cases s₁ <;> cases s₂ <;> decide

/-- Transitivity of the Klein four-group crease-flipping action on the four unit-cell phases. -/
theorem exists_flipCreases_eq (s₁ s₂ : CellPhase) :
    ∃ fb fg : Bool, flipCreases fb fg s₁ = s₂ :=
  ⟨bne s₁.blueOpen s₂.blueOpen, bne s₁.greenOpen s₂.greenOpen, flipCreases_bne s₁ s₂⟩

end CellPhase

/-! ### 3. Six major faces and rigid Euclidean cross-section / 3D geometry -/

/-- Index type `Fin 6` labeling the six major faces of a TMP unit cell (matching local indices
1 through 6 via 0-based `Fin 6` numbering). -/
abbrev FaceIdx := Fin 6

/-- Top horizontal face of a TMP unit cell (local face 1, index `0`). -/
abbrev faceTop : FaceIdx := 0

/-- Upper-right inclined green face of a TMP unit cell (local face 2, index `1`). -/
abbrev faceUpperRight : FaceIdx := 1

/-- Lower-right inclined blue face of a TMP unit cell (local face 3, index `2`). -/
abbrev faceLowerRight : FaceIdx := 2

/-- Bottom horizontal face of a TMP unit cell (local face 4, index `3`). -/
abbrev faceBottom : FaceIdx := 3

/-- Lower-left inclined green face of a TMP unit cell (local face 5, index `4`). -/
abbrev faceLowerLeft : FaceIdx := 4

/-- Upper-left inclined blue face of a TMP unit cell (local face 6, index `5`). -/
abbrev faceUpperLeft : FaceIdx := 5

/-- Rigid 2D cross-section edge vector `(m, 0)` of the horizontal top and bottom faces. -/
noncomputable def horizVec (P : TMPParams) : EuclideanSpace ℝ (Fin 2) :=
  !₂[P.m, 0]

/-- Rigid 2D cross-section edge vector of a green lateral face: `(l cos θ₀, l sin θ₀)` when open
(`g = true`) and `(l, 0)` when folded flat (`g = false`). -/
noncomputable def greenVec (P : TMPParams) (g : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if g then !₂[P.l * Real.cos P.θ₀, P.l * Real.sin P.θ₀] else !₂[P.l, 0]

/-- Rigid 2D cross-section edge vector of a blue lateral face: `(-l cos θ₀, l sin θ₀)` when open
(`b = true`) and `(-l, 0)` when folded flat (`b = false`). -/
noncomputable def blueVec (P : TMPParams) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  if b then !₂[-P.l * Real.cos P.θ₀, P.l * Real.sin P.θ₀] else !₂[-P.l, 0]

/-- Unfolding formula for `horizVec`. -/
theorem horizVec_def (P : TMPParams) : horizVec P = !₂[P.m, 0] :=
  rfl

/-- Unfolding formula for `greenVec`. -/
theorem greenVec_def (P : TMPParams) (g : Bool) :
    greenVec P g =
      if g then !₂[P.l * Real.cos P.θ₀, P.l * Real.sin P.θ₀] else !₂[P.l, 0] :=
  rfl

/-- Unfolding formula for `blueVec`. -/
theorem blueVec_def (P : TMPParams) (b : Bool) :
    blueVec P b =
      if b then !₂[-P.l * Real.cos P.θ₀, P.l * Real.sin P.θ₀] else !₂[-P.l, 0] :=
  rfl

@[simp] theorem horizVec_zero (P : TMPParams) : horizVec P 0 = P.m := rfl
@[simp] theorem horizVec_one (P : TMPParams) : horizVec P 1 = 0 := rfl
@[simp] theorem greenVec_zero (P : TMPParams) (g : Bool) :
    greenVec P g 0 = if g then P.l * Real.cos P.θ₀ else P.l := by cases g <;> rfl
@[simp] theorem greenVec_one (P : TMPParams) (g : Bool) :
    greenVec P g 1 = if g then P.l * Real.sin P.θ₀ else 0 := by cases g <;> rfl
@[simp] theorem blueVec_zero (P : TMPParams) (b : Bool) :
    blueVec P b 0 = if b then -P.l * Real.cos P.θ₀ else -P.l := by cases b <;> rfl
@[simp] theorem blueVec_one (P : TMPParams) (b : Bool) :
    blueVec P b 1 = if b then P.l * Real.sin P.θ₀ else 0 := by cases b <;> rfl

/-- Rigid-foldability length invariance: the Euclidean norm of `horizVec P` is always `P.m`. -/
@[simp]
theorem norm_horizVec (P : TMPParams) : ‖horizVec P‖ = P.m := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [horizVec_zero, horizVec_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq P.m_pos.le

/-- Rigid-foldability length invariance: the Euclidean norm of `greenVec P g` is `P.l` whether the
green crease is open or folded flat. -/
@[simp]
theorem norm_greenVec (P : TMPParams) (g : Bool) : ‖greenVec P g‖ = P.l := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  cases g
  · simp only [greenVec_zero, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, sq_abs,
      greenVec_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq P.l_pos.le
  · simp only [greenVec_zero, ↓reduceIte, Real.norm_eq_abs, sq_abs, greenVec_one]
    have hsq : (P.l * Real.cos P.θ₀) ^ 2 + (P.l * Real.sin P.θ₀) ^ 2 = P.l ^ 2 := by
      calc
        (P.l * Real.cos P.θ₀) ^ 2 + (P.l * Real.sin P.θ₀) ^ 2
            = P.l ^ 2 * (Real.cos P.θ₀ ^ 2 + Real.sin P.θ₀ ^ 2) := by ring
        _ = P.l ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq]
    exact Real.sqrt_sq P.l_pos.le

/-- Rigid-foldability length invariance: the Euclidean norm of `blueVec P b` is `P.l` whether the
blue crease is open or folded flat. -/
@[simp]
theorem norm_blueVec (P : TMPParams) (b : Bool) : ‖blueVec P b‖ = P.l := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  cases b
  · simp only [blueVec_zero, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, sq_abs, blueVec_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_sq]
    exact Real.sqrt_sq P.l_pos.le
  · simp only [blueVec_zero, ↓reduceIte, Real.norm_eq_abs, sq_abs, blueVec_one]
    have hsq : (-P.l * Real.cos P.θ₀) ^ 2 + (P.l * Real.sin P.θ₀) ^ 2 = P.l ^ 2 := by
      calc
        (-P.l * Real.cos P.θ₀) ^ 2 + (P.l * Real.sin P.θ₀) ^ 2
            = P.l ^ 2 * (Real.cos P.θ₀ ^ 2 + Real.sin P.θ₀ ^ 2) := by ring
        _ = P.l ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [hsq]
    exact Real.sqrt_sq P.l_pos.le

/-- Two green edge vectors coincide if and only if their openness flags coincide. -/
@[simp]
theorem greenVec_eq_iff (P : TMPParams) (g₁ g₂ : Bool) :
    greenVec P g₁ = greenVec P g₂ ↔ g₁ = g₂ := by
  constructor
  · intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hsin : 0 < P.l * Real.sin P.θ₀ := mul_pos P.l_pos P.sin_θ₀_pos
    cases g₁ <;> cases g₂ <;> simp only [greenVec_one, ↓reduceIte, Bool.false_eq_true] at h1
    · rfl
    · linarith
    · linarith
    · rfl
  · rintro rfl
    rfl

/-- Two blue edge vectors coincide if and only if their openness flags coincide. -/
@[simp]
theorem blueVec_eq_iff (P : TMPParams) (b₁ b₂ : Bool) :
    blueVec P b₁ = blueVec P b₂ ↔ b₁ = b₂ := by
  constructor
  · intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hsin : 0 < P.l * Real.sin P.θ₀ := mul_pos P.l_pos P.sin_θ₀_pos
    cases b₁ <;> cases b₂ <;> simp only [blueVec_one, ↓reduceIte, Bool.false_eq_true] at h1
    · rfl
    · linarith
    · linarith
    · rfl
  · rintro rfl
    rfl

/-- Holonomy linear independence: the sum of a green edge difference and a blue edge difference
vanishes in $\mathbb{R}^2$ if and only if both green flags match and both blue flags match. -/
theorem greenVec_sub_add_blueVec_sub_eq_zero_iff (P : TMPParams) (g₁ g₂ b₁ b₂ : Bool) :
    (greenVec P g₁ - greenVec P g₂) + (blueVec P b₁ - blueVec P b₂) = 0 ↔
      g₁ = g₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, greenVec_zero, greenVec_one,
      blueVec_zero, blueVec_one, neg_mul] at h0 h1
    have hsin : 0 < P.l * Real.sin P.θ₀ := mul_pos P.l_pos P.sin_θ₀_pos
    have hcos : P.l * Real.cos P.θ₀ < P.l := by
      have h1cos := mul_pos P.l_pos P.one_sub_cos_θ₀_pos
      linarith [mul_sub P.l 1 (Real.cos P.θ₀), mul_one P.l]
    cases g₁ <;> cases g₂ <;> cases b₁ <;> cases b₂ <;>
      simp only [↓reduceIte, Bool.false_eq_true] at h0 h1 <;>
      first | decide | linarith
  · rintro ⟨rfl, rfl⟩
    simp

/-- Half-scaled holonomy linear independence for face-midpoint holonomy equations. -/
theorem half_smul_greenVec_sub_add_blueVec_sub_eq_zero_iff (P : TMPParams)
    (g₁ g₂ b₁ b₂ : Bool) :
    (1 / 2 : ℝ) • (greenVec P g₁ - greenVec P g₂) +
        (1 / 2 : ℝ) • (blueVec P b₁ - blueVec P b₂) = 0 ↔
      g₁ = g₂ ∧ b₁ = b₂ := by
  rw [← smul_add, smul_eq_zero]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simpa [hhalf] using greenVec_sub_add_blueVec_sub_eq_zero_iff P g₁ g₂ b₁ b₂

/-- Equality of combined green-plus-blue cross-section displacement vectors characterizes equality
of both crease flags. -/
theorem greenVec_add_blueVec_eq_iff (P : TMPParams) (g₁ g₂ b₁ b₂ : Bool) :
    greenVec P g₁ + blueVec P b₁ = greenVec P g₂ + blueVec P b₂ ↔ g₁ = g₂ ∧ b₁ = b₂ := by
  rw [← sub_eq_zero, add_sub_add_comm]
  exact greenVec_sub_add_blueVec_sub_eq_zero_iff P g₁ g₂ b₁ b₂

/-- Starting 2D cross-section endpoint of face `f` of a TMP unit cell anchored at bottom-left
reference vertex `p` in phase `s`. -/
noncomputable def faceStart (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    FaceIdx → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => p + greenVec P s.greenOpen + blueVec P s.blueOpen
  | ⟨1, _⟩ => p + horizVec P + blueVec P s.blueOpen
  | ⟨2, _⟩ => p + horizVec P
  | ⟨3, _⟩ => p
  | ⟨4, _⟩ => p
  | ⟨5, _⟩ => p + greenVec P s.greenOpen

/-- Directed 2D cross-section edge vector along face `f` of a TMP unit cell in phase `s`. -/
noncomputable def faceDirVec (P : TMPParams) (s : CellPhase) :
    FaceIdx → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => horizVec P
  | ⟨1, _⟩ => greenVec P s.greenOpen
  | ⟨2, _⟩ => blueVec P s.blueOpen
  | ⟨3, _⟩ => horizVec P
  | ⟨4, _⟩ => greenVec P s.greenOpen
  | ⟨5, _⟩ => blueVec P s.blueOpen

/-- Ending 2D cross-section endpoint of face `f` of a TMP unit cell anchored at `p` in phase `s`. -/
noncomputable def faceEnd (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase)
    (f : FaceIdx) : EuclideanSpace ℝ (Fin 2) :=
  faceStart P p s f + faceDirVec P s f

/-- 2D cross-section midpoint of face `f` of a TMP unit cell anchored at `p` in phase `s`
(representing graph node `f` of the cell). -/
noncomputable def faceMidpoint (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase)
    (f : FaceIdx) : EuclideanSpace ℝ (Fin 2) :=
  faceStart P p s f + (1 / 2 : ℝ) • faceDirVec P s f

@[simp] theorem faceStart_zero (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceStart P p s 0 = p + greenVec P s.greenOpen + blueVec P s.blueOpen := rfl
@[simp] theorem faceStart_one (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceStart P p s 1 = p + horizVec P + blueVec P s.blueOpen := rfl
@[simp] theorem faceStart_two (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceStart P p s 2 = p + horizVec P := rfl
@[simp] theorem faceStart_three (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceStart P p s 3 = p := rfl
@[simp] theorem faceStart_four (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceStart P p s 4 = p := rfl
@[simp] theorem faceStart_five (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceStart P p s 5 = p + greenVec P s.greenOpen := rfl

@[simp] theorem faceDirVec_zero (P : TMPParams) (s : CellPhase) :
    faceDirVec P s 0 = horizVec P := rfl
@[simp] theorem faceDirVec_one (P : TMPParams) (s : CellPhase) :
    faceDirVec P s 1 = greenVec P s.greenOpen := rfl
@[simp] theorem faceDirVec_two (P : TMPParams) (s : CellPhase) :
    faceDirVec P s 2 = blueVec P s.blueOpen := rfl
@[simp] theorem faceDirVec_three (P : TMPParams) (s : CellPhase) :
    faceDirVec P s 3 = horizVec P := rfl
@[simp] theorem faceDirVec_four (P : TMPParams) (s : CellPhase) :
    faceDirVec P s 4 = greenVec P s.greenOpen := rfl
@[simp] theorem faceDirVec_five (P : TMPParams) (s : CellPhase) :
    faceDirVec P s 5 = blueVec P s.blueOpen := rfl

/-- Unfolding formula for `faceEnd`. -/
theorem faceEnd_def (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) (f : FaceIdx) :
    faceEnd P p s f = faceStart P p s f + faceDirVec P s f :=
  rfl

/-- Unfolding formula for `faceMidpoint`. -/
theorem faceMidpoint_def (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase)
    (f : FaceIdx) :
    faceMidpoint P p s f = faceStart P p s f + (1 / 2 : ℝ) • faceDirVec P s f :=
  rfl

/-- The midpoint of face `f` equals the arithmetic average of its start and end vertices. -/
theorem faceMidpoint_eq_half_smul_faceStart_add_faceEnd (P : TMPParams)
    (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) (f : FaceIdx) :
    faceMidpoint P p s f = (1 / 2 : ℝ) • (faceStart P p s f + faceEnd P p s f) := by
  ext i
  simp only [faceMidpoint_def, faceEnd_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp] theorem faceMidpoint_zero (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceMidpoint P p s 0 =
      p + greenVec P s.greenOpen + blueVec P s.blueOpen + (1 / 2 : ℝ) • horizVec P := rfl
@[simp] theorem faceMidpoint_one (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceMidpoint P p s 1 =
      p + horizVec P + blueVec P s.blueOpen + (1 / 2 : ℝ) • greenVec P s.greenOpen := rfl
@[simp] theorem faceMidpoint_two (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceMidpoint P p s 2 = p + horizVec P + (1 / 2 : ℝ) • blueVec P s.blueOpen := rfl
@[simp] theorem faceMidpoint_three (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceMidpoint P p s 3 = p + (1 / 2 : ℝ) • horizVec P := rfl
@[simp] theorem faceMidpoint_four (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceMidpoint P p s 4 = p + (1 / 2 : ℝ) • greenVec P s.greenOpen := rfl
@[simp] theorem faceMidpoint_five (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    faceMidpoint P p s 5 =
      p + greenVec P s.greenOpen + (1 / 2 : ℝ) • blueVec P s.blueOpen := rfl

/-- Translation equivariance of `faceStart`. -/
theorem faceStart_add_left (P : TMPParams) (q p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase)
    (f : FaceIdx) :
    faceStart P (q + p) s f = q + faceStart P p s f := by
  rcases f with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
  · simp [add_assoc]
  · simp [add_assoc]
  · simp [add_assoc]
  · rfl
  · rfl
  · simp [add_assoc]
  · omega

/-- Translation equivariance of `faceMidpoint`. -/
theorem faceMidpoint_add_left (P : TMPParams) (q p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase)
    (f : FaceIdx) :
    faceMidpoint P (q + p) s f = q + faceMidpoint P p s f := by
  rw [faceMidpoint_def, faceStart_add_left, add_assoc, ← faceMidpoint_def]

/-- Geometric 2D center of a TMP unit cell anchored at `p` in phase `s`. -/
noncomputable def cellCenter2D (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    EuclideanSpace ℝ (Fin 2) :=
  p + (1 / 2 : ℝ) • horizVec P + (1 / 2 : ℝ) • greenVec P s.greenOpen +
    (1 / 2 : ℝ) • blueVec P s.blueOpen

/-- Unfolding formula for `cellCenter2D`. -/
theorem cellCenter2D_def (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    cellCenter2D P p s =
      p + (1 / 2 : ℝ) • horizVec P + (1 / 2 : ℝ) • greenVec P s.greenOpen +
        (1 / 2 : ℝ) • blueVec P s.blueOpen :=
  rfl

/-- The 2D cell center is the midpoint of the segment joining the bottom and top face midpoints. -/
theorem cellCenter2D_eq_half_smul_faceMidpoint_bottom_add_top (P : TMPParams)
    (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    cellCenter2D P p s =
      (1 / 2 : ℝ) • (faceMidpoint P p s faceBottom + faceMidpoint P p s faceTop) := by
  ext i
  simp only [cellCenter2D_def, faceMidpoint_three, faceMidpoint_zero, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Opposite-face midpoint symmetry: `cellCenter2D` is also the midpoint of `faceLowerLeft` and
`faceUpperRight`. -/
theorem cellCenter2D_eq_half_smul_faceMidpoint_lowerLeft_add_upperRight (P : TMPParams)
    (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    cellCenter2D P p s =
      (1 / 2 : ℝ) • (faceMidpoint P p s faceLowerLeft + faceMidpoint P p s faceUpperRight) := by
  ext i
  simp only [cellCenter2D_def, faceMidpoint_four, faceMidpoint_one, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Opposite-face midpoint symmetry: `cellCenter2D` is also the midpoint of `faceUpperLeft` and
`faceLowerRight`. -/
theorem cellCenter2D_eq_half_smul_faceMidpoint_upperLeft_add_lowerRight (P : TMPParams)
    (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    cellCenter2D P p s =
      (1 / 2 : ℝ) • (faceMidpoint P p s faceUpperLeft + faceMidpoint P p s faceLowerRight) := by
  ext i
  simp only [cellCenter2D_def, faceMidpoint_five, faceMidpoint_two, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- 3D midpoint of face `f` in `EuclideanSpace ℝ (Fin 3)`, lifting the 2D cross-section coordinates
`(x, z)` into the mid-depth plane `y = (1 / 2) * P.depthThickness` of the extruded origami tube. -/
noncomputable def faceMidpoint3D (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase)
    (f : FaceIdx) : EuclideanSpace ℝ (Fin 3) :=
  !₂[faceMidpoint P p s f 0, (1 / 2 : ℝ) * P.depthThickness, faceMidpoint P p s f 1]

/-- Unfolding formula for `faceMidpoint3D`. -/
theorem faceMidpoint3D_def (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase)
    (f : FaceIdx) :
    faceMidpoint3D P p s f =
      !₂[faceMidpoint P p s f 0, (1 / 2 : ℝ) * P.depthThickness, faceMidpoint P p s f 1] :=
  rfl

@[simp] theorem faceMidpoint3D_zero_coord (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2))
    (s : CellPhase) (f : FaceIdx) : faceMidpoint3D P p s f 0 = faceMidpoint P p s f 0 := rfl
@[simp] theorem faceMidpoint3D_one_coord (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2))
    (s : CellPhase) (f : FaceIdx) : faceMidpoint3D P p s f 1 = (1 / 2 : ℝ) * P.depthThickness := rfl
@[simp] theorem faceMidpoint3D_two_coord (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2))
    (s : CellPhase) (f : FaceIdx) : faceMidpoint3D P p s f 2 = faceMidpoint P p s f 1 := rfl

/-- Isometric squared-distance reduction: the squared Euclidean distance between any two 3D face
midpoints in the mid-depth plane equals the squared Euclidean distance between their 2D
cross-section midpoints. -/
theorem dist_sq_faceMidpoint3D_eq (P : TMPParams) (p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (s₁ s₂ : CellPhase) (f₁ f₂ : FaceIdx) :
    ‖faceMidpoint3D P p₁ s₁ f₁ - faceMidpoint3D P p₂ s₂ f₂‖ ^ 2 =
      ‖faceMidpoint P p₁ s₁ f₁ - faceMidpoint P p₂ s₂ f₂‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp only [PiLp.sub_apply, faceMidpoint3D_zero_coord, faceMidpoint3D_one_coord,
    faceMidpoint3D_two_coord, sub_self]
  ring

/-- Norm preservation between 3D mid-depth face midpoints and 2D cross-section midpoints. -/
theorem norm_faceMidpoint3D_sub_eq (P : TMPParams) (p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (s₁ s₂ : CellPhase) (f₁ f₂ : FaceIdx) :
    ‖faceMidpoint3D P p₁ s₁ f₁ - faceMidpoint3D P p₂ s₂ f₂‖ =
      ‖faceMidpoint P p₁ s₁ f₁ - faceMidpoint P p₂ s₂ f₂‖ := by
  have hsq := dist_sq_faceMidpoint3D_eq P p₁ p₂ s₁ s₂ f₁ f₂
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (faceMidpoint P p₁ s₁ f₁ - _)),
    hsq]

/-- Coincidence of 3D mid-depth face midpoints is equivalent to coincidence of 2D cross-section
midpoints. -/
@[simp]
theorem faceMidpoint3D_eq_iff (P : TMPParams) (p₁ p₂ : EuclideanSpace ℝ (Fin 2))
    (s₁ s₂ : CellPhase) (f₁ f₂ : FaceIdx) :
    faceMidpoint3D P p₁ s₁ f₁ = faceMidpoint3D P p₂ s₂ f₂ ↔
      faceMidpoint P p₁ s₁ f₁ = faceMidpoint P p₂ s₂ f₂ := by
  rw [← sub_eq_zero, ← norm_eq_zero, norm_faceMidpoint3D_sub_eq, norm_eq_zero, sub_eq_zero]

/-! ### 4. Cell height, reentrant waist, cross-sectional area, and 3D volume -/

/-- Vertical cross-sectional height of a TMP unit cell in phase `s`. -/
noncomputable def cellHeight (P : TMPParams) (s : CellPhase) : ℝ :=
  (if s.blueOpen then P.l * Real.sin P.θ₀ else 0) +
    (if s.greenOpen then P.l * Real.sin P.θ₀ else 0)

/-- Unfolding formula for `cellHeight`. -/
theorem cellHeight_def (P : TMPParams) (s : CellPhase) :
    cellHeight P s =
      (if s.blueOpen then P.l * Real.sin P.θ₀ else 0) +
        (if s.greenOpen then P.l * Real.sin P.θ₀ else 0) := rfl

@[simp] theorem cellHeight_tmp (P : TMPParams) : cellHeight P .tmp = 2 * P.l * Real.sin P.θ₀ := by
  simp only [cellHeight_def, CellPhase.blueOpen_tmp, ↓reduceIte, CellPhase.greenOpen_tmp]; ring
@[simp] theorem cellHeight_otPlus (P : TMPParams) :
    cellHeight P .otPlus = P.l * Real.sin P.θ₀ := by simp [cellHeight_def]
@[simp] theorem cellHeight_otMinus (P : TMPParams) :
    cellHeight P .otMinus = P.l * Real.sin P.θ₀ := by simp [cellHeight_def]
@[simp] theorem cellHeight_defect (P : TMPParams) :
    cellHeight P .defect = 0 := by simp [cellHeight_def]

/-- `cellHeight P s` equals the vertical displacement from the bottom face midpoint to the top face
midpoint of the unit cell. -/
theorem cellHeight_eq_faceMidpoint_sub (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2))
    (s : CellPhase) :
    cellHeight P s = (faceMidpoint P p s faceTop - faceMidpoint P p s faceBottom) 1 := by
  simp only [cellHeight_def, faceMidpoint_zero, faceMidpoint_three, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, horizVec_one, smul_eq_mul, mul_zero, add_zero, greenVec_one,
    blueVec_one]
  ring

/-- The vertical height of a TMP unit cell is nonnegative in every phase. -/
theorem cellHeight_nonneg (P : TMPParams) (s : CellPhase) : 0 ≤ cellHeight P s := by
  have h1 : 0 < P.l * Real.sin P.θ₀ := mul_pos P.l_pos P.sin_θ₀_pos
  have h2 : 0 < 2 * P.l * Real.sin P.θ₀ := mul_pos (by linarith [P.l_pos]) P.sin_θ₀_pos
  cases s <;>
    simp only [cellHeight_tmp, cellHeight_otPlus, cellHeight_otMinus, cellHeight_defect] <;>
    linarith

/-- The vertical height of a TMP unit cell vanishes if and only if the cell is in the `defect`
phase. -/
@[simp]
theorem cellHeight_eq_zero_iff (P : TMPParams) (s : CellPhase) :
    cellHeight P s = 0 ↔ s = .defect := by
  cases s <;> simp [P.l_pos.ne', P.sin_θ₀_pos.ne']

/-- Horizontal width $m - 2 l \cos \theta_0$ between the left and right reentrant waist vertices of
a deployed `tmp` bellows cell. -/
noncomputable def waistWidth (P : TMPParams) : ℝ :=
  P.m - 2 * P.l * Real.cos P.θ₀

/-- Unfolding formula for `waistWidth`. -/
theorem waistWidth_def (P : TMPParams) : waistWidth P = P.m - 2 * P.l * Real.cos P.θ₀ :=
  rfl

/-- Because $2l < m$ and $\cos \theta_0 \le 1$, the waist width of a `tmp` cell is strictly
positive, preventing opposite lateral creases from colliding. -/
theorem waistWidth_pos (P : TMPParams) : 0 < waistWidth P := by
  rw [waistWidth_def]
  have hcos : Real.cos P.θ₀ ≤ 1 := Real.cos_le_one P.θ₀
  have hmul : 2 * P.l * Real.cos P.θ₀ ≤ 2 * P.l * 1 := by
    have h2l : 0 ≤ 2 * P.l := by linarith [P.l_pos]
    exact mul_le_mul_of_nonneg_left hcos h2l
  linarith [P.two_mul_l_lt_m]

/-- Reentrant narrowing: whenever $\theta_0 < \pi / 2$, the `tmp` waist width is strictly narrower
than the top and bottom horizontal face width $m$. -/
theorem waistWidth_lt_m (P : TMPParams) (hθ : P.θ₀ < Real.pi / 2) : waistWidth P < P.m := by
  rw [waistWidth_def]
  have hcos : 0 < Real.cos P.θ₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [P.θ₀_pos, Real.pi_pos], hθ⟩
  have hprod : 0 < 2 * P.l * Real.cos P.θ₀ := mul_pos (by linarith [P.l_pos]) hcos
  linarith

/-- In the `tmp` phase, the vector from the left waist vertex (`faceStart ... faceUpperLeft`) to
the right waist vertex (`faceStart ... faceUpperRight`) is purely horizontal of length
`waistWidth P`. -/
theorem waist_vec_tmp (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) :
    faceStart P p .tmp faceUpperRight - faceStart P p .tmp faceUpperLeft =
      !₂[waistWidth P, 0] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, faceStart_one, faceStart_five, PiLp.add_apply,
      horizVec_zero, CellPhase.blueOpen_tmp, blueVec_zero, ↓reduceIte, CellPhase.greenOpen_tmp,
      greenVec_zero, waistWidth_def, Matrix.cons_val_zero]
    ring
  · simp only [Fin.mk_one, PiLp.sub_apply, faceStart_one, faceStart_five, PiLp.add_apply,
      horizVec_one, CellPhase.blueOpen_tmp, blueVec_one, ↓reduceIte, CellPhase.greenOpen_tmp,
      greenVec_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- Cross-sectional area enclosed by a TMP unit cell in phase `s`. -/
noncomputable def cellCrossArea (P : TMPParams) (s : CellPhase) : ℝ :=
  match s with
  | .tmp => 2 * (P.m - P.l * Real.cos P.θ₀) * P.l * Real.sin P.θ₀
  | .otPlus => (P.m - P.l) * P.l * Real.sin P.θ₀
  | .otMinus => (P.m - P.l) * P.l * Real.sin P.θ₀
  | .defect => 0

@[simp] theorem cellCrossArea_tmp (P : TMPParams) :
    cellCrossArea P .tmp = 2 * (P.m - P.l * Real.cos P.θ₀) * P.l * Real.sin P.θ₀ := rfl
@[simp] theorem cellCrossArea_otPlus (P : TMPParams) :
    cellCrossArea P .otPlus = (P.m - P.l) * P.l * Real.sin P.θ₀ := rfl
@[simp] theorem cellCrossArea_otMinus (P : TMPParams) :
    cellCrossArea P .otMinus = (P.m - P.l) * P.l * Real.sin P.θ₀ := rfl
@[simp] theorem cellCrossArea_defect (P : TMPParams) : cellCrossArea P .defect = 0 := rfl

/-- Mirror-symmetric origami tube phases `otPlus` and `otMinus` have equal cross-sectional area. -/
theorem cellCrossArea_otPlus_eq_otMinus (P : TMPParams) :
    cellCrossArea P .otPlus = cellCrossArea P .otMinus := rfl

/-- Counterclockwise 6-vertex boundary cycle of the 2D cross-section polygon of a TMP unit cell
anchored at `p` in phase `s`. -/
noncomputable def cellPolygon (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    Fin 6 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => p + horizVec P
  | ⟨2, _⟩ => p + horizVec P + blueVec P s.blueOpen
  | ⟨3, _⟩ => p + horizVec P + blueVec P s.blueOpen + greenVec P s.greenOpen
  | ⟨4, _⟩ => p + greenVec P s.greenOpen + blueVec P s.blueOpen
  | ⟨5, _⟩ => p + greenVec P s.greenOpen

/-- Signed Euclidean shoelace area of a 6-vertex planar polygon `v : Fin 6 → ℝ²`. -/
noncomputable def shoelaceArea (v : Fin 6 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 6, (v i 0 * v (i + 1) 1 - v (i + 1) 0 * v i 1)

/-- Unfolding formula for `shoelaceArea`. -/
theorem shoelaceArea_def (v : Fin 6 → EuclideanSpace ℝ (Fin 2)) :
    shoelaceArea v = (1 / 2 : ℝ) * ∑ i : Fin 6, (v i 0 * v (i + 1) 1 - v (i + 1) 0 * v i 1) :=
  rfl

/-- The cross-sectional area `cellCrossArea P s` equals the planar shoelace area of the 6-vertex
deployed unit-cell boundary polygon `cellPolygon P p s` for every anchor `p` and phase `s`. -/
theorem shoelaceArea_cellPolygon (P : TMPParams) (p : EuclideanSpace ℝ (Fin 2)) (s : CellPhase) :
    shoelaceArea (cellPolygon P p s) = cellCrossArea P s := by
  rw [shoelaceArea_def, Fin.sum_univ_six]
  change (1 / 2 : ℝ) *
      ((cellPolygon P p s 0 0 * cellPolygon P p s 1 1 -
          cellPolygon P p s 1 0 * cellPolygon P p s 0 1) +
        (cellPolygon P p s 1 0 * cellPolygon P p s 2 1 -
          cellPolygon P p s 2 0 * cellPolygon P p s 1 1) +
        (cellPolygon P p s 2 0 * cellPolygon P p s 3 1 -
          cellPolygon P p s 3 0 * cellPolygon P p s 2 1) +
        (cellPolygon P p s 3 0 * cellPolygon P p s 4 1 -
          cellPolygon P p s 4 0 * cellPolygon P p s 3 1) +
        (cellPolygon P p s 4 0 * cellPolygon P p s 5 1 -
          cellPolygon P p s 5 0 * cellPolygon P p s 4 1) +
        (cellPolygon P p s 5 0 * cellPolygon P p s 0 1 -
          cellPolygon P p s 0 0 * cellPolygon P p s 5 1)) = cellCrossArea P s
  cases s <;>
    simp only [cellPolygon, PiLp.add_apply, horizVec_zero, horizVec_one, greenVec_zero,
      greenVec_one, blueVec_zero, blueVec_one, CellPhase.blueOpen_tmp, CellPhase.greenOpen_tmp,
      CellPhase.blueOpen_otPlus, CellPhase.greenOpen_otPlus, CellPhase.blueOpen_otMinus,
      CellPhase.greenOpen_otMinus, CellPhase.blueOpen_defect, CellPhase.greenOpen_defect,
      ↓reduceIte, Bool.false_eq_true, cellCrossArea_tmp, cellCrossArea_otPlus,
      cellCrossArea_otMinus, cellCrossArea_defect] <;>
    ring

/-- Trapezoid decomposition of `cellCrossArea P .tmp`: the `tmp` cross-section consists of two
congruent symmetric trapezoids of parallel bases `P.m` and `waistWidth P` and height
`P.l * Real.sin P.θ₀`. -/
theorem cellCrossArea_tmp_eq_trapezoids (P : TMPParams) :
    cellCrossArea P .tmp =
      2 * ((1 / 2 : ℝ) * (P.m + waistWidth P) * (P.l * Real.sin P.θ₀)) := by
  rw [cellCrossArea_tmp, waistWidth_def]
  ring

/-- The cross-sectional area of a TMP unit cell is nonnegative in all four phases. -/
theorem cellCrossArea_nonneg (P : TMPParams) (s : CellPhase) : 0 ≤ cellCrossArea P s := by
  have hmlc := P.m_sub_l_mul_cos_θ₀_pos.le
  have hml := P.m_sub_l_pos.le
  have hl := P.l_pos.le
  have hs := P.sin_θ₀_pos.le
  cases s <;> simp only [cellCrossArea_tmp, cellCrossArea_otPlus, cellCrossArea_otMinus,
    cellCrossArea_defect] <;> positivity

/-- The cross-sectional area vanishes if and only if the cell is in the flat `defect` phase. -/
@[simp]
theorem cellCrossArea_eq_zero_iff (P : TMPParams) (s : CellPhase) :
    cellCrossArea P s = 0 ↔ s = .defect := by
  cases s <;>
    simp [P.l_pos.ne', P.sin_θ₀_pos.ne', P.m_sub_l_pos.ne', P.m_sub_l_mul_cos_θ₀_pos.ne']

/-- The cross-sectional area is strictly positive if and only if the phase is not `defect`. -/
theorem cellCrossArea_pos_iff (P : TMPParams) (s : CellPhase) :
    0 < cellCrossArea P s ↔ s ≠ .defect := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, cellCrossArea_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨cellCrossArea_nonneg P s, h⟩⟩

/-- Enclosed 3D volume `P.depthThickness * cellCrossArea P s` of an extruded TMP unit cell in
phase `s`. -/
noncomputable def cellVolume (P : TMPParams) (s : CellPhase) : ℝ :=
  P.depthThickness * cellCrossArea P s

/-- Unfolding formula for `cellVolume`. -/
theorem cellVolume_def (P : TMPParams) (s : CellPhase) :
    cellVolume P s = P.depthThickness * cellCrossArea P s :=
  rfl

@[simp]
theorem cellVolume_defect (P : TMPParams) : cellVolume P .defect = 0 := by
  simp [cellVolume_def]

/-- The 3D volume of a TMP unit cell is nonnegative in every phase. -/
theorem cellVolume_nonneg (P : TMPParams) (s : CellPhase) : 0 ≤ cellVolume P s :=
  mul_nonneg P.depthThickness_pos.le (cellCrossArea_nonneg P s)

/-- A TMP unit cell occupies zero 3D volume if and only if it is in the flat `defect` phase. -/
@[simp]
theorem cellVolume_eq_zero_iff (P : TMPParams) (s : CellPhase) :
    cellVolume P s = 0 ↔ s = .defect := by
  rw [cellVolume_def, mul_eq_zero]
  simp [P.depthThickness_ne_zero]

/-- A TMP unit cell occupies strictly positive 3D volume if and only if its phase is not
`defect`. -/
theorem cellVolume_pos_iff (P : TMPParams) (s : CellPhase) :
    0 < cellVolume P s ↔ s ≠ .defect := by
  rw [cellVolume_def, mul_pos_iff_of_pos_left P.depthThickness_pos]
  exact cellCrossArea_pos_iff P s

/-- Mirror-symmetric origami tube phases `otPlus` and `otMinus` enclose identical 3D volume. -/
theorem cellVolume_otPlus_eq_otMinus (P : TMPParams) :
    cellVolume P .otPlus = cellVolume P .otMinus :=
  rfl

end Papers.arxiv_2107_05139
