module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Kumaraswamy, Srinivas Vivek,
   "Cryptanalysis of the Privacy-Preserving Ride-Hailing Service TRACE", arXiv:2111.05238,
   https://arxiv.org/abs/2111.05238, DOI: https://doi.org/10.1007/978-3-030-92518-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Core Definitions for TRACE and Its Cryptanalysis

Core geometric types, point-in-quadrant tests, security parameter constraints, and
protocol masking/unmasking operations for the privacy-preserving ride-hailing service
TRACE (Wang et al., 2018), following Section 2 of Kumaraswamy and Vivek
(`arXiv:2111.05238`).

## Main definitions

* `Papers.arxiv_2111_05238.Point`, `Quadrant`, `Quadtree`: 2D coordinates, 4-vertex
  quadrants, and `m`-node quadtrees.
* `Papers.arxiv_2111_05238.axisRect`, `subdivideRect`: axis-aligned rectangles and
  4-child quadtree subdivisions.
* `Papers.arxiv_2111_05238.quadrantSideScore`, `PointInQuadrant`: signed edge-test
  functional `S_j` (Eq. (1), `main.tex:113`) and quadrant membership predicate.
* `Papers.arxiv_2111_05238.SecurityParamsValid`: security-parameter inequalities
  (Eq. (2), `main.tex:287–291`).
* `Papers.arxiv_2111_05238.MaskedVertex`, `maskVertex`, `maskQuadrant`,
  `maskQuadtree`, `maskQuadtreeFresh`: Step 1 quadtree masking with shared 24 masks
  `a_{jh}` and with `24 * m` fresh masks `a_{ijh}` (`main.tex:213–232, 536`).
* `Papers.arxiv_2111_05238.MaskedLocPair`, `maskLocationRaw`,
  `maskLocationPermuted`: Step 2 RV/RC location masking and `S_4` permutation
  (`main.tex:235–251`).
* `Papers.arxiv_2111_05238.step3B1`, `step3B2`, `step3BPrime`, `step3Diff`: Step 3
  unmasking computations (`main.tex:255–274`).
* `Papers.arxiv_2111_05238.rcMaskD`, `rcE`, `srvMaskF`, `srvI`, `step7J`,
  `step7JPrime`, `step7K`: Steps 4, 6, and 7 circle-range query operations
  (`main.tex:296–331`).

## Main results

* `Papers.arxiv_2111_05238.quadrantSideScore_eq_cross`: Eq. (1) equals the 2D
  oriented edge cross product.
* `Papers.arxiv_2111_05238.pointInQuadrant_axisRect_iff`: for an axis-aligned
  rectangle, `S_j ≥ 0` for all `j` characterizes rectangle membership.
* `Papers.arxiv_2111_05238.recommendedParams_valid` and
  `secondExperimentParams_not_valid`: verification of Eq. (2) on the two parameter
  tuples in Section 4.1 (`main.tex:292, 634`).
-/

public section

namespace Papers.arxiv_2111_05238

/-! ### Geometric Preliminaries (Section 2.1, `main.tex:98–115`) -/

/-- A point `(x, y)` in two-dimensional space over a coordinate ring `R`. -/
@[ext]
structure Point (R : Type*) where
  /-- The horizontal coordinate `x`. -/
  x : R
  /-- The vertical coordinate `y`. -/
  y : R
deriving DecidableEq, Repr

/-- Map a function across both coordinates of a `Point`. -/
@[expose] def Point.map {R S : Type*} (f : R → S) (P : Point R) : Point S where
  x := f P.x
  y := f P.y

@[simp] theorem Point.map_x {R S : Type*} (f : R → S) (P : Point R) :
    (P.map f).x = f P.x := rfl

@[simp] theorem Point.map_y {R S : Type*} (f : R → S) (P : Point R) :
    (P.map f).y = f P.y := rfl

instance {R : Type*} [Fintype R] : Fintype (Point R) :=
  Fintype.ofEquiv (R × R)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun P ↦ (P.x, P.y)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A quadtree node representing a quadrant specified by four ordered vertices
`N_{i,0}, N_{i,1}, N_{i,2}, N_{i,3}` (indexed anticlockwise in `Fin 4`). -/
@[ext]
structure Quadrant (R : Type*) where
  /-- The four corner vertices of the quadrant. -/
  vertex : Fin 4 → Point R
deriving DecidableEq

/-- Map a function across all four vertices of a `Quadrant`. -/
@[expose] def Quadrant.map {R S : Type*} (f : R → S) (Q : Quadrant R) : Quadrant S where
  vertex j := (Q.vertex j).map f

@[simp] theorem Quadrant.map_vertex {R S : Type*} (f : R → S) (Q : Quadrant R) (j : Fin 4) :
    (Q.map f).vertex j = (Q.vertex j).map f := rfl

instance {R : Type*} [Fintype R] : Fintype (Quadrant R) :=
  Fintype.ofEquiv (Fin 4 → Point R)
    { toFun := fun v ↦ ⟨v⟩
      invFun := fun Q ↦ Q.vertex
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- An `m`-node quadtree `N = (N_1, ..., N_m)`. -/
abbrev Quadtree (m : ℕ) (R : Type*) := Fin m → Quadrant R

/-- The anticlockwise-ordered axis-aligned rectangle `[x₀, x₁] × [y₀, y₁]` with
vertices `(x₀, y₀), (x₁, y₀), (x₁, y₁), (x₀, y₁)`. -/
@[expose] def axisRect {R : Type*} (x₀ y₀ x₁ y₁ : R) : Quadrant R where
  vertex
    | 0 => ⟨x₀, y₀⟩
    | 1 => ⟨x₁, y₀⟩
    | 2 => ⟨x₁, y₁⟩
    | 3 => ⟨x₀, y₁⟩

@[simp] theorem axisRect_vertex_0 {R : Type*} (x₀ y₀ x₁ y₁ : R) :
    (axisRect x₀ y₀ x₁ y₁).vertex 0 = ⟨x₀, y₀⟩ := rfl

@[simp] theorem axisRect_vertex_1 {R : Type*} (x₀ y₀ x₁ y₁ : R) :
    (axisRect x₀ y₀ x₁ y₁).vertex 1 = ⟨x₁, y₀⟩ := rfl

@[simp] theorem axisRect_vertex_2 {R : Type*} (x₀ y₀ x₁ y₁ : R) :
    (axisRect x₀ y₀ x₁ y₁).vertex 2 = ⟨x₁, y₁⟩ := rfl

@[simp] theorem axisRect_vertex_3 {R : Type*} (x₀ y₀ x₁ y₁ : R) :
    (axisRect x₀ y₀ x₁ y₁).vertex 3 = ⟨x₀, y₁⟩ := rfl

/-- Mapping a function over an axis-aligned rectangle maps its four boundary
coordinates. -/
@[simp] theorem axisRect_map {R S : Type*} (f : R → S) (x₀ y₀ x₁ y₁ : R) :
    (axisRect x₀ y₀ x₁ y₁).map f = axisRect (f x₀) (f y₀) (f x₁) (f y₁) := by
  ext j <;> fin_cases j <;> rfl

/-- Subdivide `[x₀, x₂] × [y₀, y₂]` at interior split point `(x₁, y₁)` into its
four child subquadrants (bottom-left, bottom-right, top-right, top-left). -/
@[expose] def subdivideRect {R : Type*} (x₀ x₁ x₂ y₀ y₁ y₂ : R) : Quadtree 4 R
  | 0 => axisRect x₀ y₀ x₁ y₁
  | 1 => axisRect x₁ y₀ x₂ y₁
  | 2 => axisRect x₁ y₁ x₂ y₂
  | 3 => axisRect x₀ y₁ x₁ y₂

/-- Child `0` (bottom-left) of `subdivideRect`. -/
@[simp] theorem subdivideRect_0 {R : Type*} (x₀ x₁ x₂ y₀ y₁ y₂ : R) :
    subdivideRect x₀ x₁ x₂ y₀ y₁ y₂ 0 = axisRect x₀ y₀ x₁ y₁ := rfl

/-- Child `1` (bottom-right) of `subdivideRect`. -/
@[simp] theorem subdivideRect_1 {R : Type*} (x₀ x₁ x₂ y₀ y₁ y₂ : R) :
    subdivideRect x₀ x₁ x₂ y₀ y₁ y₂ 1 = axisRect x₁ y₀ x₂ y₁ := rfl

/-- Child `2` (top-right) of `subdivideRect`. -/
@[simp] theorem subdivideRect_2 {R : Type*} (x₀ x₁ x₂ y₀ y₁ y₂ : R) :
    subdivideRect x₀ x₁ x₂ y₀ y₁ y₂ 2 = axisRect x₁ y₁ x₂ y₂ := rfl

/-- Child `3` (top-left) of `subdivideRect`. -/
@[simp] theorem subdivideRect_3 {R : Type*} (x₀ x₁ x₂ y₀ y₁ y₂ : R) :
    subdivideRect x₀ x₁ x₂ y₀ y₁ y₂ 3 = axisRect x₀ y₁ x₁ y₂ := rfl

/-- Signed edge functional `S_j` from Eq. (1) (`main.tex:113`), where `j' = j + 1`
in `Fin 4` corresponds to `(j mod 4) + 1` in 1-based indexing. -/
@[expose] def quadrantSideScore {R : Type*} [Ring R] (Q : Quadrant R) (P : Point R)
    (j : Fin 4) : R :=
  let v := Q.vertex j
  let v' := Q.vertex (j + 1)
  (P.x * v.y + P.y * v'.x + v.x * v'.y) - (P.x * v'.y + P.y * v.x + v'.x * v.y)

/-- Eq. (1) equals the 2D oriented cross product `(v' - v) × (P - v)`. -/
theorem quadrantSideScore_eq_cross {R : Type*} [CommRing R] (Q : Quadrant R) (P : Point R)
    (j : Fin 4) :
    quadrantSideScore Q P j =
      ((Q.vertex (j + 1)).x - (Q.vertex j).x) * (P.y - (Q.vertex j).y) -
        ((Q.vertex (j + 1)).y - (Q.vertex j).y) * (P.x - (Q.vertex j).x) := by
  simp only [quadrantSideScore]
  ring

/-- The TRACE point-in-quadrant predicate (`main.tex:115`): `P` lies in `Q` iff
`S_j ≥ 0` for all four edges `j : Fin 4`. -/
def PointInQuadrant {R : Type*} [Ring R] [LE R] (Q : Quadrant R) (P : Point R) : Prop :=
  ∀ j : Fin 4, 0 ≤ quadrantSideScore Q P j

/-- Unfolding characterization of `PointInQuadrant`. -/
theorem pointInQuadrant_iff {R : Type*} [Ring R] [LE R] (Q : Quadrant R) (P : Point R) :
    PointInQuadrant Q P ↔ ∀ j : Fin 4, 0 ≤ quadrantSideScore Q P j :=
  Iff.rfl

/-- For an axis-aligned rectangle `[x₀, x₁] × [y₀, y₁]` with `x₀ < x₁` and
`y₀ < y₁`, `PointInQuadrant` holds iff `x₀ ≤ P.x ≤ x₁` and `y₀ ≤ P.y ≤ y₁`. -/
theorem pointInQuadrant_axisRect_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {x₀ y₀ x₁ y₁ : R} (hx : x₀ < x₁) (hy : y₀ < y₁) (P : Point R) :
    PointInQuadrant (axisRect x₀ y₀ x₁ y₁) P ↔
      x₀ ≤ P.x ∧ P.x ≤ x₁ ∧ y₀ ≤ P.y ∧ P.y ≤ y₁ := by
  have hxpos : 0 < x₁ - x₀ := sub_pos.mpr hx
  have hypos : 0 < y₁ - y₀ := sub_pos.mpr hy
  have h0 : quadrantSideScore (axisRect x₀ y₀ x₁ y₁) P 0 = (x₁ - x₀) * (P.y - y₀) := by
    rw [quadrantSideScore_eq_cross]; change (x₁ - x₀) * (P.y - y₀) - (y₀ - y₀) * (P.x - x₀) = _
    ring
  have h1 : quadrantSideScore (axisRect x₀ y₀ x₁ y₁) P 1 = (y₁ - y₀) * (x₁ - P.x) := by
    rw [quadrantSideScore_eq_cross]; change (x₁ - x₁) * (P.y - y₀) - (y₁ - y₀) * (P.x - x₁) = _
    ring
  have h2 : quadrantSideScore (axisRect x₀ y₀ x₁ y₁) P 2 = (x₁ - x₀) * (y₁ - P.y) := by
    rw [quadrantSideScore_eq_cross]; change (x₀ - x₁) * (P.y - y₁) - (y₁ - y₁) * (P.x - x₁) = _
    ring
  have h3 : quadrantSideScore (axisRect x₀ y₀ x₁ y₁) P 3 = (y₁ - y₀) * (P.x - x₀) := by
    rw [quadrantSideScore_eq_cross]; change (x₀ - x₀) * (P.y - y₁) - (y₀ - y₁) * (P.x - x₀) = _
    ring
  constructor
  · intro h
    have s0 := h 0; rw [h0] at s0
    have s1 := h 1; rw [h1] at s1
    have s2 := h 2; rw [h2] at s2
    have s3 := h 3; rw [h3] at s3
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right s3 hypos)
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right s1 hypos)
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right s0 hxpos)
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right s2 hxpos)
  · rintro ⟨hx0, hx1, hy0, hy1⟩ j
    fin_cases j
    · change 0 ≤ quadrantSideScore (axisRect x₀ y₀ x₁ y₁) P 0
      rw [h0]; exact mul_nonneg hxpos.le (sub_nonneg.mpr hy0)
    · change 0 ≤ quadrantSideScore (axisRect x₀ y₀ x₁ y₁) P 1
      rw [h1]; exact mul_nonneg hypos.le (sub_nonneg.mpr hx1)
    · change 0 ≤ quadrantSideScore (axisRect x₀ y₀ x₁ y₁) P 2
      rw [h2]; exact mul_nonneg hxpos.le (sub_nonneg.mpr hy1)
    · change 0 ≤ quadrantSideScore (axisRect x₀ y₀ x₁ y₁) P 3
      rw [h3]; exact mul_nonneg hypos.le (sub_nonneg.mpr hx0)

/-! ### Security Parameter Inequalities (Eq. (2), `main.tex:287–292, 634`) -/

/-- The TRACE security parameter constraints from Eq. (2) (`main.tex:287–291`):
`k₄ + 2 k₂ < k₁`, `k₂ + k₃ < k₁`, and `k₃ + k₄ < k₂`. -/
def SecurityParamsValid (k₁ k₂ k₃ k₄ : ℕ) : Prop :=
  k₄ + 2 * k₂ < k₁ ∧ k₂ + k₃ < k₁ ∧ k₃ + k₄ < k₂

/-- Characterization of `SecurityParamsValid` by its three inequalities. -/
theorem securityParamsValid_iff (k₁ k₂ k₃ k₄ : ℕ) :
    SecurityParamsValid k₁ k₂ k₃ k₄ ↔
      k₄ + 2 * k₂ < k₁ ∧ k₂ + k₃ < k₁ ∧ k₃ + k₄ < k₂ :=
  Iff.rfl

/-- The TRACE recommended parameters `(k₁, k₂, k₃, k₄) = (512, 160, 75, 75)`
(`main.tex:292`) satisfy Eq. (2). -/
theorem recommendedParams_valid : SecurityParamsValid 512 160 75 75 := by
  refine ⟨by omega, by omega, by omega⟩

/-- The second experimental parameter tuple `(2048, 1000, 400, 400)` cited in
Section 4.1 (`main.tex:634`) does not satisfy the first inequality
`k₄ + 2 k₂ < k₁` of Eq. (2), since `400 + 2 * 1000 = 2400 ≥ 2048`. -/
theorem secondExperimentParams_not_valid : ¬ SecurityParamsValid 2048 1000 400 400 := by
  rintro ⟨h1, _, _⟩
  omega

/-! ### Step 1: Quadtree Masking (`main.tex:204–233, 536`) -/

/-- Six masked modular coordinates `EN_{ij1}, ..., EN_{ij6} ∈ ZMod p` associated
with vertex `j` of quadrant `i` in Step 1 (`main.tex:213–224`). -/
@[ext]
structure MaskedVertex (p : ℕ) where
  /-- `EN_{ij1} = s (x_{Nij} α + a_{j1}) mod p`. -/
  e1 : ZMod p
  /-- `EN_{ij2} = s (y_{Nij} α + a_{j2}) mod p`. -/
  e2 : ZMod p
  /-- `EN_{ij3} = s (x_{Nij'} α + a_{j3}) mod p`. -/
  e3 : ZMod p
  /-- `EN_{ij4} = s (y_{Nij'} α + a_{j4}) mod p`. -/
  e4 : ZMod p
  /-- `EN_{ij5} = s (x_{Nij} y_{Nij'} α + a_{j5}) mod p`. -/
  e5 : ZMod p
  /-- `EN_{ij6} = s (x_{Nij'} y_{Nij} α + a_{j6}) mod p`. -/
  e6 : ZMod p
deriving DecidableEq

instance (p : ℕ) : Nonempty (MaskedVertex p) :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

instance (p : ℕ) [NeZero p] : Fintype (MaskedVertex p) :=
  Fintype.ofEquiv (ZMod p × ZMod p × ZMod p × ZMod p × ZMod p × ZMod p)
    { toFun := fun ⟨e1, e2, e3, e4, e5, e6⟩ ↦ ⟨e1, e2, e3, e4, e5, e6⟩
      invFun := fun v ↦ (v.e1, v.e2, v.e3, v.e4, v.e5, v.e6)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Step 1 vertex masking (`main.tex:214–219`) over `ZMod p`. -/
@[expose] def maskVertex (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) : MaskedVertex p :=
  let v := Q.vertex j
  let v' := Q.vertex (j + 1)
  { e1 := s * (v.x * α + a j 0)
    e2 := s * (v.y * α + a j 1)
    e3 := s * (v'.x * α + a j 2)
    e4 := s * (v'.y * α + a j 3)
    e5 := s * (v.x * v'.y * α + a j 4)
    e6 := s * (v'.x * v.y * α + a j 5) }

/-- First masked entry `EN_{ij1}` of `maskVertex`. -/
theorem maskVertex_e1 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskVertex p α s Q a j).e1 = s * ((Q.vertex j).x * α + a j 0) := rfl

/-- Second masked entry `EN_{ij2}` of `maskVertex`. -/
theorem maskVertex_e2 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskVertex p α s Q a j).e2 = s * ((Q.vertex j).y * α + a j 1) := rfl

/-- Third masked entry `EN_{ij3}` of `maskVertex`. -/
theorem maskVertex_e3 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskVertex p α s Q a j).e3 = s * ((Q.vertex (j + 1)).x * α + a j 2) := rfl

/-- Fourth masked entry `EN_{ij4}` of `maskVertex`. -/
theorem maskVertex_e4 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskVertex p α s Q a j).e4 = s * ((Q.vertex (j + 1)).y * α + a j 3) := rfl

/-- Fifth masked entry `EN_{ij5}` of `maskVertex`. -/
theorem maskVertex_e5 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskVertex p α s Q a j).e5 = s * ((Q.vertex j).x * (Q.vertex (j + 1)).y * α + a j 4) := rfl

/-- Sixth masked entry `EN_{ij6}` of `maskVertex`. -/
theorem maskVertex_e6 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskVertex p α s Q a j).e6 = s * ((Q.vertex (j + 1)).x * (Q.vertex j).y * α + a j 5) := rfl

/-- Step 1 quadrant masking `EN_i = (EN_{i,0}, ..., EN_{i,3})`. -/
@[expose] def maskQuadrant (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) : Fin 4 → MaskedVertex p :=
  maskVertex p α s Q a

/-- First masked entry `EN_{ij1}` of `maskQuadrant`. -/
theorem maskQuadrant_e1 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q a j).e1 = s * ((Q.vertex j).x * α + a j 0) := rfl

/-- Second masked entry `EN_{ij2}` of `maskQuadrant`. -/
theorem maskQuadrant_e2 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q a j).e2 = s * ((Q.vertex j).y * α + a j 1) := rfl

/-- Third masked entry `EN_{ij3}` of `maskQuadrant`. -/
theorem maskQuadrant_e3 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q a j).e3 = s * ((Q.vertex (j + 1)).x * α + a j 2) := rfl

/-- Fourth masked entry `EN_{ij4}` of `maskQuadrant`. -/
theorem maskQuadrant_e4 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q a j).e4 = s * ((Q.vertex (j + 1)).y * α + a j 3) := rfl

/-- Fifth masked entry `EN_{ij5}` of `maskQuadrant`. -/
theorem maskQuadrant_e5 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q a j).e5 = s * ((Q.vertex j).x * (Q.vertex (j + 1)).y * α + a j 4) := rfl

/-- Sixth masked entry `EN_{ij6}` of `maskQuadrant`. -/
theorem maskQuadrant_e6 (p : ℕ) (α s : ZMod p) (Q : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q a j).e6 = s * ((Q.vertex (j + 1)).x * (Q.vertex j).y * α + a j 5) := rfl

/-- Original TRACE Step 1 quadtree masking (`main.tex:208–232`), reusing the
same 24 random values `a_{jh}` across all `m` quadrants. -/
@[expose] def maskQuadtree {m : ℕ} (p : ℕ) (α s : ZMod p) (N : Quadtree m (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) : Fin m → Fin 4 → MaskedVertex p :=
  fun i ↦ maskQuadrant p α s (N i) a

/-- Node-wise projection of `maskQuadtree` to `maskQuadrant`. -/
theorem maskQuadtree_node {m : ℕ} (p : ℕ) (α s : ZMod p) (N : Quadtree m (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (i : Fin m) :
    maskQuadtree p α s N a i = maskQuadrant p α s (N i) a := rfl

/-- Modified TRACE Step 1 quadtree masking (`main.tex:536–539`), using `24 * m`
fresh random values `a_{ijh}` across the `m` quadrants. -/
@[expose] def maskQuadtreeFresh {m : ℕ} (p : ℕ) (α s : ZMod p) (N : Quadtree m (ZMod p))
    (a : Fin m → Fin 4 → Fin 6 → ZMod p) : Fin m → Fin 4 → MaskedVertex p :=
  fun i ↦ maskQuadrant p α s (N i) (a i)

/-- Node-wise projection of `maskQuadtreeFresh` to `maskQuadrant`. -/
theorem maskQuadtreeFresh_node {m : ℕ} (p : ℕ) (α s : ZMod p) (N : Quadtree m (ZMod p))
    (a : Fin m → Fin 4 → Fin 6 → ZMod p) (i : Fin m) :
    maskQuadtreeFresh p α s N a i = maskQuadrant p α s (N i) (a i) := rfl

/-! ### Step 2 & Step 3: RV Location Masking and RS Unmasking (`main.tex:235–285`) -/

/-- A pair `A_{ij} = (A_{ij1}, A_{ij2}) ∈ ZMod p × ZMod p` computed in Step 2
(`main.tex:236–240`). -/
@[ext]
structure MaskedLocPair (p : ℕ) where
  /-- `A_{ij1} = r_{ij} α (x_V EN_{ij4} + y_V EN_{ij1} + EN_{ij6}) mod p`. -/
  a1 : ZMod p
  /-- `A_{ij2} = r_{ij} α (x_V EN_{ij2} + y_V EN_{ij3} + EN_{ij5}) mod p`. -/
  a2 : ZMod p
deriving DecidableEq

instance (p : ℕ) : Nonempty (MaskedLocPair p) :=
  ⟨⟨0, 0⟩⟩

instance (p : ℕ) [NeZero p] : Fintype (MaskedLocPair p) :=
  Fintype.ofEquiv (ZMod p × ZMod p)
    { toFun := fun ⟨a1, a2⟩ ↦ ⟨a1, a2⟩
      invFun := fun v ↦ (v.a1, v.a2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Step 2 unpermuted location masking (`main.tex:237–238`) for a single quadrant. -/
@[expose] def maskLocationRaw (p : ℕ) (α : ZMod p) (EN : Fin 4 → MaskedVertex p)
    (P : Point (ZMod p)) (r : Fin 4 → ZMod p) : Fin 4 → MaskedLocPair p :=
  fun j ↦
    let e := EN j
    { a1 := r j * α * (P.x * e.e4 + P.y * e.e1 + e.e6)
      a2 := r j * α * (P.x * e.e2 + P.y * e.e3 + e.e5) }

/-- First entry `A_{ij1}` of `maskLocationRaw`. -/
@[simp] theorem maskLocationRaw_a1 (p : ℕ) (α : ZMod p) (EN : Fin 4 → MaskedVertex p)
    (P : Point (ZMod p)) (r : Fin 4 → ZMod p) (j : Fin 4) :
    (maskLocationRaw p α EN P r j).a1 =
      r j * α * (P.x * (EN j).e4 + P.y * (EN j).e1 + (EN j).e6) := rfl

/-- Second entry `A_{ij2}` of `maskLocationRaw`. -/
@[simp] theorem maskLocationRaw_a2 (p : ℕ) (α : ZMod p) (EN : Fin 4 → MaskedVertex p)
    (P : Point (ZMod p)) (r : Fin 4 → ZMod p) (j : Fin 4) :
    (maskLocationRaw p α EN P r j).a2 =
      r j * α * (P.x * (EN j).e2 + P.y * (EN j).e3 + (EN j).e5) := rfl

/-- Scaling property of `maskLocationRaw`: multiplying `α` and `r j` scales both
coordinates of entry `j` by `r j * α`. -/
theorem maskLocationRaw_scale (p : ℕ) (α : ZMod p) (EN : Fin 4 → MaskedVertex p)
    (P : Point (ZMod p)) (r : Fin 4 → ZMod p) (j : Fin 4) :
    (maskLocationRaw p α EN P r j).a1 =
        (r j * α) * (maskLocationRaw p 1 EN P (fun _ ↦ 1) j).a1 ∧
      (maskLocationRaw p α EN P r j).a2 =
        (r j * α) * (maskLocationRaw p 1 EN P (fun _ ↦ 1) j).a2 := by
  simp only [maskLocationRaw_a1, maskLocationRaw_a2, one_mul, and_self]

/-- Step 2 permuted location masking (`main.tex:242–250`), reordering the four
vertex entries by a permutation `π : Equiv.Perm (Fin 4)`. -/
@[expose] def maskLocationPermuted (p : ℕ) (α : ZMod p) (EN : Fin 4 → MaskedVertex p)
    (P : Point (ZMod p)) (r : Fin 4 → ZMod p) (π : Equiv.Perm (Fin 4)) :
    Fin 4 → MaskedLocPair p :=
  fun j ↦ maskLocationRaw p α EN P r (π j)

/-- Indexing `maskLocationPermuted` at `j` returns the raw entry at `π j`. -/
theorem maskLocationPermuted_at (p : ℕ) (α : ZMod p) (EN : Fin 4 → MaskedVertex p)
    (P : Point (ZMod p)) (r : Fin 4 → ZMod p) (π : Equiv.Perm (Fin 4)) (j : Fin 4) :
    maskLocationPermuted p α EN P r π j = maskLocationRaw p α EN P r (π j) := rfl

/-- Step 3 computation `B_{ij1} = (s⁻¹ A_{ij1}) mod p` as a canonical natural
number in `{0, ..., p - 1}` (`main.tex:256`). -/
@[expose] def step3B1 (p : ℕ) (s : ZMod p) (pair : MaskedLocPair p) : ℕ :=
  (s⁻¹ * pair.a1).val

/-- Congruence of `step3B1` in the `a1` component of `pair`. -/
theorem step3B1_congr_a1 {p : ℕ} {s : ZMod p} {pair₁ pair₂ : MaskedLocPair p}
    (h : pair₁.a1 = pair₂.a1) : step3B1 p s pair₁ = step3B1 p s pair₂ := by
  simp only [step3B1, h]

/-- Exact integer recovery of `step3B1` when `s⁻¹ * pair.a1 = (n : ZMod p)` with `n < p`. -/
theorem step3B1_eq_of_eq_natCast {p n : ℕ} {s : ZMod p} {pair : MaskedLocPair p}
    (h : s⁻¹ * pair.a1 = (n : ZMod p)) (hnp : n < p) : step3B1 p s pair = n := by
  have : NeZero p := ⟨by omega⟩
  rw [step3B1, h, ZMod.val_natCast, Nat.mod_eq_of_lt hnp]

/-- Step 3 computation `B_{ij2} = (s⁻¹ A_{ij2}) mod p` as a canonical natural
number in `{0, ..., p - 1}` (`main.tex:265`). -/
@[expose] def step3B2 (p : ℕ) (s : ZMod p) (pair : MaskedLocPair p) : ℕ :=
  (s⁻¹ * pair.a2).val

/-- Congruence of `step3B2` in the `a2` component of `pair`. -/
theorem step3B2_congr_a2 {p : ℕ} {s : ZMod p} {pair₁ pair₂ : MaskedLocPair p}
    (h : pair₁.a2 = pair₂.a2) : step3B2 p s pair₁ = step3B2 p s pair₂ := by
  simp only [step3B2, h]

/-- Exact integer recovery of `step3B2` when `s⁻¹ * pair.a2 = (n : ZMod p)` with `n < p`. -/
theorem step3B2_eq_of_eq_natCast {p n : ℕ} {s : ZMod p} {pair : MaskedLocPair p}
    (h : s⁻¹ * pair.a2 = (n : ZMod p)) (hnp : n < p) : step3B2 p s pair = n := by
  have : NeZero p := ⟨by omega⟩
  rw [step3B2, h, ZMod.val_natCast, Nat.mod_eq_of_lt hnp]

/-- Step 3 division `(b - (b mod α²)) / α²` (`main.tex:260, 266`). -/
@[expose] def step3BPrime (α b : ℕ) : ℕ :=
  (b - b % α ^ 2) / α ^ 2

/-- For every `α, b : ℕ`, `(b - (b % α²)) / α² = b / α²`. -/
theorem step3BPrime_eq_div (α b : ℕ) : step3BPrime α b = b / α ^ 2 := by
  by_cases hα : α ^ 2 = 0
  · simp [step3BPrime, hα]
  · have hdiv : b - b % α ^ 2 = α ^ 2 * (b / α ^ 2) := by
      have h := Nat.div_add_mod b (α ^ 2)
      omega
    rw [step3BPrime, hdiv, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hα)]

/-- Step 3 signed difference `B_{ij} = B'_{ij2} - B'_{ij1}` (`main.tex:271`). -/
@[expose] def step3Diff (p α : ℕ) (s : ZMod p) (pair : MaskedLocPair p) : ℤ :=
  (step3BPrime α (step3B2 p s pair) : ℤ) - (step3BPrime α (step3B1 p s pair) : ℤ)

/-- Integer-division form of `step3Diff`. -/
theorem step3Diff_eq_sub_div (p α : ℕ) (s : ZMod p) (pair : MaskedLocPair p) :
    step3Diff p α s pair =
      ((step3B2 p s pair / α ^ 2 : ℕ) : ℤ) - ((step3B1 p s pair / α ^ 2 : ℕ) : ℤ) := by
  rw [step3Diff, step3BPrime_eq_div, step3BPrime_eq_div]

/-! ### Steps 4, 6, 7: RC Circle-Range Query Operations (`main.tex:294–339`) -/

/-- Step 4 masked RC tuple `D = (D₁, D₂, D₃, D₄)` (`main.tex:298–302`). -/
@[ext]
structure RcMaskedD (p' : ℕ) where
  /-- `D₁ = s' (x_{CP} α' + d₁) mod p'`. -/
  d1 : ZMod p'
  /-- `D₂ = s' (y_{CP} α' + d₂) mod p'`. -/
  d2 : ZMod p'
  /-- `D₃ = s' d₃ mod p'`. -/
  d3 : ZMod p'
  /-- `D₄ = s' d₄ mod p'`. -/
  d4 : ZMod p'
deriving DecidableEq

/-- Step 4 masking of RC's pick-up point `(x_{CP}, y_{CP})` (`main.tex:298–301`). -/
@[expose] def rcMaskD (p' : ℕ) (α' s' : ZMod p') (P_CP : Point (ZMod p'))
    (d : Fin 4 → ZMod p') : RcMaskedD p' where
  d1 := s' * (P_CP.x * α' + d 0)
  d2 := s' * (P_CP.y * α' + d 1)
  d3 := s' * d 2
  d4 := s' * d 3

/-- First entry `D₁` of `rcMaskD`. -/
@[simp] theorem rcMaskD_d1 (p' : ℕ) (α' s' : ZMod p') (P_CP : Point (ZMod p'))
    (d : Fin 4 → ZMod p') : (rcMaskD p' α' s' P_CP d).d1 = s' * (P_CP.x * α' + d 0) := rfl

/-- Second entry `D₂` of `rcMaskD`. -/
@[simp] theorem rcMaskD_d2 (p' : ℕ) (α' s' : ZMod p') (P_CP : Point (ZMod p'))
    (d : Fin 4 → ZMod p') : (rcMaskD p' α' s' P_CP d).d2 = s' * (P_CP.y * α' + d 1) := rfl

/-- Third entry `D₃` of `rcMaskD`. -/
@[simp] theorem rcMaskD_d3 (p' : ℕ) (α' s' : ZMod p') (P_CP : Point (ZMod p'))
    (d : Fin 4 → ZMod p') : (rcMaskD p' α' s' P_CP d).d3 = s' * d 2 := rfl

/-- Fourth entry `D₄` of `rcMaskD`. -/
@[simp] theorem rcMaskD_d4 (p' : ℕ) (α' s' : ZMod p') (P_CP : Point (ZMod p'))
    (d : Fin 4 → ZMod p') : (rcMaskD p' α' s' P_CP d).d4 = s' * d 3 := rfl

/-- Step 4 scalar `E = x_{CP}² + y_{CP}² - R²` (`main.tex:303`). -/
@[expose] def rcE (P_CP : Point ℤ) (R : ℤ) : ℤ :=
  P_CP.x ^ 2 + P_CP.y ^ 2 - R ^ 2

/-- Step 6 SRV aggregated masked term `F = r₃ (F₁ + F₂ + F₃ + F₄)` over
`ZMod p'` (`main.tex:311–315`). -/
@[expose] def srvMaskF (p' : ℕ) (α' : ZMod p') (D : RcMaskedD p') (P_SV : Point (ZMod p'))
    (r₁ r₂ r₃ : ZMod p') : ZMod p' :=
  let f1 := P_SV.x * α' * D.d1
  let f2 := P_SV.y * α' * D.d2
  let f3 := r₁ * D.d3
  let f4 := r₂ * D.d4
  r₃ * (f1 + f2 + f3 + f4)

/-- Algebraic expansion of `srvMaskF` evaluated on Step 4's masked tuple `rcMaskD`. -/
theorem srvMaskF_rcMaskD (p' : ℕ) (α' s' : ZMod p') (P_CP P_SV : Point (ZMod p'))
    (d : Fin 4 → ZMod p') (r₁ r₂ r₃ : ZMod p') :
    srvMaskF p' α' (rcMaskD p' α' s' P_CP d) P_SV r₁ r₂ r₃ =
      s' * (r₃ * (α' ^ 2 * (P_CP.x * P_SV.x + P_CP.y * P_SV.y) +
        (α' * (P_SV.x * d 0 + P_SV.y * d 1) + r₁ * d 2 + r₂ * d 3))) := by
  simp only [srvMaskF, rcMaskD_d1, rcMaskD_d2, rcMaskD_d3, rcMaskD_d4]
  ring

/-- Step 6 scalar `I = r₃ (x_{SV}² + y_{SV}² + E)` (`main.tex:316`). -/
@[expose] def srvI (P_SV : Point ℤ) (E r₃ : ℤ) : ℤ :=
  r₃ * (P_SV.x ^ 2 + P_SV.y ^ 2 + E)

/-- Step 7 computation `J = (s'⁻¹ F) mod p'` as a canonical natural number
(`main.tex:322`). -/
@[expose] def step7J (p' : ℕ) (s' F : ZMod p') : ℕ :=
  (s'⁻¹ * F).val

/-- Exact integer recovery of `step7J` when `s'⁻¹ * F = (n : ZMod p')` with `n < p'`. -/
theorem step7J_eq_of_eq_natCast {p' n : ℕ} {s' F : ZMod p'}
    (h : s'⁻¹ * F = (n : ZMod p')) (hnp : n < p') : step7J p' s' F = n := by
  have : NeZero p' := ⟨by omega⟩
  rw [step7J, h, ZMod.val_natCast, Nat.mod_eq_of_lt hnp]

/-- Step 7 division `J' = (J - (J mod α'²)) / α'²` (`main.tex:325`). -/
@[expose] def step7JPrime (α' J : ℕ) : ℕ :=
  step3BPrime α' J

/-- Integer-division characterization of `step7JPrime`. -/
theorem step7JPrime_eq_div (α' J : ℕ) : step7JPrime α' J = J / α' ^ 2 :=
  step3BPrime_eq_div α' J

/-- Step 7 decision value `K = I - 2 J'` (`main.tex:326`). -/
@[expose] def step7K (I : ℤ) (J' : ℕ) : ℤ :=
  I - 2 * (J' : ℤ)

/-- Expanded form of `step7K` applied to `srvI` and `rcE`. -/
theorem step7K_srvI_rcE (P_CP P_SV : Point ℤ) (R r₃ : ℤ) (J' : ℕ) :
    step7K (srvI P_SV (rcE P_CP R) r₃) J' =
      r₃ * (P_SV.x ^ 2 + P_SV.y ^ 2 + P_CP.x ^ 2 + P_CP.y ^ 2 - R ^ 2) - 2 * (J' : ℤ) := by
  simp only [step7K, srvI, rcE]
  ring

end Papers.arxiv_2111_05238
