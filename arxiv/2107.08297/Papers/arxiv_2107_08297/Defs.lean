module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tin Vu, Sara Migliorini, Ahmed Eldawy,
   Alberto Belussi, "Spatial Data Generators", arXiv:2107.08297,
   https://arxiv.org/abs/2107.08297. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Spatial Data Generators (`arXiv:2107.08297`)

This module defines the foundational geometric objects, scalar sampling primitives
(Equations (1)–(3)), rejection-sampling generator schema (Algorithm 1, `algo:basicGen`),
affine transformation matrices (Section 3.1, Equation (6)), and dataset descriptors
(Section 1, Section 3.3, Table 1) from Tin Vu, Sara Migliorini, Ahmed Eldawy, and Alberto
Belussi, *Spatial Data Generators* (`arXiv:2107.08297`, `main.tex`).

## Main definitions

* `Papers.arxiv_2107_08297.Box2D`: axis-aligned rectangle `Box(x, y, w, h)` with lower-left
  corner `(x, y)` and dimensions `(w, h)` (`main.tex:324`).
* `Papers.arxiv_2107_08297.unitSquareSet`: two-dimensional reference space `[0, 1]^2`
  (`main.tex:304`).
* `Papers.arxiv_2107_08297.bernoulliSample`, `uniformSample`, `boxMullerSin`, `boxMullerPair`:
  primitive samplers for Equations (1)–(3) (`main.tex:306-321`).
* `Papers.arxiv_2107_08297.basicGen`: Algorithm 1 (`algo:basicGen`, `main.tex:328-345`).
* `Papers.arxiv_2107_08297.AffineMatrix2D`: 2D affine transformation parameters `(a₁, …, a₆)`
  with canonical conversions to `Matrix (Fin 3) (Fin 3) ℝ` and `AffineMap ℝ (ℝ × ℝ) (ℝ × ℝ)`
  (`main.tex:507-533`).
* `Papers.arxiv_2107_08297.DistributionID`, `SimpleDatasetDescriptor`,
  `CompoundDatasetDescriptor`: dataset identifiers (`main.tex:280-289, 548-569`).
-/

public section

namespace Papers.arxiv_2107_08297

/-- The two-dimensional reference space `[0, 1]^2` containing generated spatial datasets
(`main.tex:304`). -/
def unitSquareSet : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Membership characterization for `unitSquareSet`. -/
theorem mem_unitSquareSet_iff (p : ℝ × ℝ) :
    p ∈ unitSquareSet ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [unitSquareSet, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- `unitSquareSet` equals the product `Set.Icc 0 1 ×ˢ Set.Icc 0 1`. -/
theorem unitSquareSet_eq_prod :
    unitSquareSet = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rfl

/-- The `d`-dimensional reference hypercube `[0, 1]^d` (`main.tex:304`). -/
def unitCubeSet (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Membership characterization for `unitCubeSet`. -/
theorem mem_unitCubeSet_iff {d : ℕ} (x : Fin d → ℝ) :
    x ∈ unitCubeSet d ↔ ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [unitCubeSet, Set.mem_univ_pi]
  simp only [Set.mem_Icc]

/-- An axis-aligned 2D rectangle `Box(x, y, w, h)` with lower-left corner `(x, y)` and
dimensions `w` (width) and `h` (height), following `main.tex:324`. -/
@[ext]
structure Box2D where
  /-- Horizontal coordinate of the lower-left corner. -/
  x : ℝ
  /-- Vertical coordinate of the lower-left corner. -/
  y : ℝ
  /-- Width along the horizontal axis. -/
  w : ℝ
  /-- Height along the vertical axis. -/
  h : ℝ

namespace Box2D

/-- The unit square `Box(0, 0, 1, 1)` used to initialize the parcel generator
(`main.tex:478`). -/
def unitSquare : Box2D :=
  ⟨0, 0, 1, 1⟩

@[simp]
theorem unitSquare_x : unitSquare.x = 0 := by rfl

@[simp]
theorem unitSquare_y : unitSquare.y = 0 := by rfl

@[simp]
theorem unitSquare_w : unitSquare.w = 1 := by rfl

@[simp]
theorem unitSquare_h : unitSquare.h = 1 := by rfl

/-- Predicate that a box has nonnegative width and height. -/
def NonnegDims (b : Box2D) : Prop :=
  0 ≤ b.w ∧ 0 ≤ b.h

/-- Characterization of `Box2D.NonnegDims`. -/
theorem nonnegDims_iff (b : Box2D) : b.NonnegDims ↔ 0 ≤ b.w ∧ 0 ≤ b.h := by
  rfl

/-- Predicate that a box has strictly positive width and height. -/
def PosDims (b : Box2D) : Prop :=
  0 < b.w ∧ 0 < b.h

/-- Characterization of `Box2D.PosDims`. -/
theorem posDims_iff (b : Box2D) : b.PosDims ↔ 0 < b.w ∧ 0 < b.h := by
  rfl

/-- Strictly positive dimensions imply nonnegative dimensions. -/
theorem PosDims.nonneg {b : Box2D} (hb : b.PosDims) : b.NonnegDims :=
  ⟨le_of_lt hb.1, le_of_lt hb.2⟩

/-- The unit square has strictly positive dimensions. -/
theorem posDims_unitSquare : unitSquare.PosDims :=
  ⟨by norm_num [unitSquare], by norm_num [unitSquare]⟩

/-- The unit square has nonnegative dimensions. -/
theorem nonnegDims_unitSquare : unitSquare.NonnegDims :=
  posDims_unitSquare.nonneg

/-- The closed axis-aligned rectangle `[x, x + w] × [y, y + h]` represented by a `Box2D`. -/
def toSet (b : Box2D) : Set (ℝ × ℝ) :=
  Set.Icc b.x (b.x + b.w) ×ˢ Set.Icc b.y (b.y + b.h)

/-- Membership characterization for `Box2D.toSet`. -/
theorem mem_toSet_iff (b : Box2D) (p : ℝ × ℝ) :
    p ∈ b.toSet ↔ b.x ≤ p.1 ∧ p.1 ≤ b.x + b.w ∧ b.y ≤ p.2 ∧ p.2 ≤ b.y + b.h := by
  rw [toSet, Set.mem_prod, Set.mem_Icc, Set.mem_Icc, and_assoc]

/-- The open interior `(x, x + w) × (y, y + h)` of a `Box2D`. -/
def interiorSet (b : Box2D) : Set (ℝ × ℝ) :=
  Set.Ioo b.x (b.x + b.w) ×ˢ Set.Ioo b.y (b.y + b.h)

/-- Membership characterization for `Box2D.interiorSet`. -/
theorem mem_interiorSet_iff (b : Box2D) (p : ℝ × ℝ) :
    p ∈ b.interiorSet ↔ b.x < p.1 ∧ p.1 < b.x + b.w ∧ b.y < p.2 ∧ p.2 < b.y + b.h := by
  rw [interiorSet, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo, and_assoc]

/-- The interior of a box is contained in its closed rectangle. -/
theorem interiorSet_subset_toSet (b : Box2D) : b.interiorSet ⊆ b.toSet := by
  intro p hp
  rw [mem_interiorSet_iff] at hp
  rw [mem_toSet_iff]
  exact ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2.1, le_of_lt hp.2.2.2⟩

/-- The closed set of `unitSquare` is `unitSquareSet`. -/
@[simp]
theorem toSet_unitSquare : unitSquare.toSet = unitSquareSet := by
  ext p
  rw [mem_toSet_iff, mem_unitSquareSet_iff]
  simp

/-- The lower-left corner `(x, y)` of a box. -/
def lowerLeft (b : Box2D) : ℝ × ℝ :=
  (b.x, b.y)

@[simp]
theorem lowerLeft_eq (b : Box2D) : b.lowerLeft = (b.x, b.y) := by rfl

/-- The upper-right corner `(x + w, y + h)` of a box. -/
def upperRight (b : Box2D) : ℝ × ℝ :=
  (b.x + b.w, b.y + b.h)

@[simp]
theorem upperRight_eq (b : Box2D) : b.upperRight = (b.x + b.w, b.y + b.h) := by rfl

/-- The four corners of a box: lower-left, lower-right, upper-left, upper-right. -/
def corners (b : Box2D) : Fin 4 → ℝ × ℝ
  | ⟨0, _⟩ => (b.x, b.y)
  | ⟨1, _⟩ => (b.x + b.w, b.y)
  | ⟨2, _⟩ => (b.x, b.y + b.h)
  | ⟨3, _⟩ => (b.x + b.w, b.y + b.h)

@[simp]
theorem corners_zero (b : Box2D) : b.corners 0 = (b.x, b.y) := by rfl

@[simp]
theorem corners_one (b : Box2D) : b.corners 1 = (b.x + b.w, b.y) := by rfl

@[simp]
theorem corners_two (b : Box2D) : b.corners 2 = (b.x, b.y + b.h) := by rfl

@[simp]
theorem corners_three (b : Box2D) : b.corners 3 = (b.x + b.w, b.y + b.h) := by rfl

/-- Every corner of a box with nonnegative dimensions lies in `b.toSet`. -/
theorem corners_mem_toSet {b : Box2D} (hb : b.NonnegDims) (i : Fin 4) :
    b.corners i ∈ b.toSet := by
  rw [nonnegDims_iff] at hb
  rw [mem_toSet_iff]
  fin_cases i <;> dsimp [corners] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The geometric center `(x + w / 2, y + h / 2)` of a box. -/
noncomputable def center (b : Box2D) : ℝ × ℝ :=
  (b.x + b.w / 2, b.y + b.h / 2)

/-- The area `w * h` of a box. -/
def area (b : Box2D) : ℝ :=
  b.w * b.h

@[simp]
theorem area_mk (x y w h : ℝ) : (Box2D.mk x y w h).area = w * h := by rfl

/-- Formula for `Box2D.area`. -/
theorem area_eq_mul (b : Box2D) : b.area = b.w * b.h := by rfl

@[simp]
theorem area_unitSquare : unitSquare.area = 1 := by
  simp [area, unitSquare]

/-- A box with nonnegative dimensions has nonnegative area. -/
theorem area_nonneg {b : Box2D} (hb : b.NonnegDims) : 0 ≤ b.area :=
  mul_nonneg hb.1 hb.2

/-- A box with strictly positive dimensions has strictly positive area. -/
theorem area_pos {b : Box2D} (hb : b.PosDims) : 0 < b.area :=
  mul_pos hb.1 hb.2

/-- Construct a box from its center `(x, y)` and dimensions `(w, h)`, as in
Algorithm 1 (`algo:basicGen`, `main.tex:339`): `Box(x - w / 2, y - h / 2, w, h)`. -/
noncomputable def ofCenter (x y w h : ℝ) : Box2D :=
  ⟨x - w / 2, y - h / 2, w, h⟩

@[simp]
theorem ofCenter_x (x y w h : ℝ) : (ofCenter x y w h).x = x - w / 2 := by rfl

@[simp]
theorem ofCenter_y (x y w h : ℝ) : (ofCenter x y w h).y = y - h / 2 := by rfl

@[simp]
theorem ofCenter_w (x y w h : ℝ) : (ofCenter x y w h).w = w := by rfl

@[simp]
theorem ofCenter_h (x y w h : ℝ) : (ofCenter x y w h).h = h := by rfl

/-- The geometric center of `Box2D.ofCenter x y w h` is `(x, y)` (`main.tex:324, 339`). -/
@[simp]
theorem center_ofCenter (x y w h : ℝ) : (ofCenter x y w h).center = (x, y) := by
  ext <;> simp [ofCenter, center]

/-- Construct the normalized axis-aligned box determined by two opposite corners `p` and `q`. -/
def ofOppositeCorners (p q : ℝ × ℝ) : Box2D :=
  ⟨min p.1 q.1, min p.2 q.2, |q.1 - p.1|, |q.2 - p.2|⟩

@[simp]
theorem ofOppositeCorners_x (p q : ℝ × ℝ) : (ofOppositeCorners p q).x = min p.1 q.1 := by rfl

@[simp]
theorem ofOppositeCorners_y (p q : ℝ × ℝ) : (ofOppositeCorners p q).y = min p.2 q.2 := by rfl

@[simp]
theorem ofOppositeCorners_w (p q : ℝ × ℝ) : (ofOppositeCorners p q).w = |q.1 - p.1| := by rfl

@[simp]
theorem ofOppositeCorners_h (p q : ℝ × ℝ) : (ofOppositeCorners p q).h = |q.2 - p.2| := by rfl

/-- `ofOppositeCorners` always has nonnegative dimensions. -/
theorem nonnegDims_ofOppositeCorners (p q : ℝ × ℝ) : (ofOppositeCorners p q).NonnegDims :=
  ⟨abs_nonneg _, abs_nonneg _⟩

/-- The closed set of `ofOppositeCorners p q` is `[min p.1 q.1, max p.1 q.1] ×
[min p.2 q.2, max p.2 q.2]`. -/
theorem toSet_ofOppositeCorners (p q : ℝ × ℝ) :
    (ofOppositeCorners p q).toSet =
      Set.Icc (min p.1 q.1) (max p.1 q.1) ×ˢ Set.Icc (min p.2 q.2) (max p.2 q.2) := by
  have h1 : min p.1 q.1 + |q.1 - p.1| = max p.1 q.1 := by
    rcases le_total p.1 q.1 with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  have h2 : min p.2 q.2 + |q.2 - p.2| = max p.2 q.2 := by
    rcases le_total p.2 q.2 with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  simp [ofOppositeCorners, toSet, h1, h2]

end Box2D

/-- Bernoulli sampler `Bernoulli(p)` from a uniform draw `u ∈ [0, 1)` (Equation (1),
`main.tex:306-313`). -/
noncomputable def bernoulliSample (p u : ℝ) : ℕ :=
  @ite ℕ (u < p) (Classical.propDecidable _) 1 0

/-- Evaluation of `bernoulliSample` when `u < p`. -/
theorem bernoulliSample_of_lt {p u : ℝ} (h : u < p) : bernoulliSample p u = 1 := by
  classical
  simp [bernoulliSample, h]

/-- Evaluation of `bernoulliSample` when `p ≤ u`. -/
theorem bernoulliSample_of_le {p u : ℝ} (h : p ≤ u) : bernoulliSample p u = 0 := by
  classical
  simp [bernoulliSample, not_lt.mpr h]

/-- Boolean form of Equation (1), `Bernoulli(p)` (`main.tex:306-313`). -/
noncomputable def bernoulliBool (p u : ℝ) : Bool :=
  @decide (u < p) (Classical.propDecidable _)

/-- Characterization of `bernoulliBool p u = true`. -/
theorem bernoulliBool_eq_true_iff (p u : ℝ) : bernoulliBool p u = true ↔ u < p := by
  classical
  simp [bernoulliBool]

/-- `bernoulliSample` takes value `1` when `bernoulliBool` is `true` and `0` otherwise. -/
theorem bernoulliSample_eq_cond_bernoulliBool (p u : ℝ) :
    bernoulliSample p u = if bernoulliBool p u then 1 else 0 := by
  classical
  unfold bernoulliSample bernoulliBool
  by_cases h : u < p <;> simp [h]

/-- Uniform sampler `U(a, b) = (b - a) * u + a` from `u ∈ [0, 1)` (Equation (2),
`main.tex:315-317`). -/
def uniformSample (a b u : ℝ) : ℝ :=
  (b - a) * u + a

/-- Formula for `uniformSample`. -/
theorem uniformSample_apply (a b u : ℝ) : uniformSample a b u = (b - a) * u + a := by rfl

/-- `uniformSample 0 1` is the identity on `ℝ`. -/
@[simp]
theorem uniformSample_zero_one (u : ℝ) : uniformSample 0 1 u = u := by
  simp [uniformSample]

/-- `uniformSample a a` is constantly `a`. -/
@[simp]
theorem uniformSample_self (a u : ℝ) : uniformSample a a u = a := by
  simp [uniformSample]

/-- If `a ≤ b` and `u ∈ [0, 1]`, then `uniformSample a b u ∈ [a, b]`. -/
theorem uniformSample_mem_Icc {a b u : ℝ} (hab : a ≤ b) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    uniformSample a b u ∈ Set.Icc a b := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨?_, ?_⟩
  · dsimp [uniformSample]; nlinarith [hba]
  · dsimp [uniformSample]; nlinarith [hba]

/-- If `a < b` and `u ∈ [0, 1)`, then `uniformSample a b u ∈ [a, b)`. -/
theorem uniformSample_mem_Ico {a b u : ℝ} (hab : a < b) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    uniformSample a b u ∈ Set.Ico a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨?_, ?_⟩
  · dsimp [uniformSample]; nlinarith [hba]
  · dsimp [uniformSample]; nlinarith [hba]

/-- Box–Muller standard bivariate normal transform mapping `(u₁, u₂)` to
`(√(-2 ln u₁) cos(2π u₂), √(-2 ln u₁) sin(2π u₂))` (`main.tex:319-321`, Box & Muller 1958). -/
noncomputable def boxMullerPair (u₁ u₂ : ℝ) : ℝ × ℝ :=
  (Real.sqrt (-2 * Real.log u₁) * Real.cos (2 * Real.pi * u₂),
   Real.sqrt (-2 * Real.log u₁) * Real.sin (2 * Real.pi * u₂))

/-- First coordinate of `boxMullerPair`. -/
theorem boxMullerPair_fst (u₁ u₂ : ℝ) :
    (boxMullerPair u₁ u₂).1 = Real.sqrt (-2 * Real.log u₁) * Real.cos (2 * Real.pi * u₂) := by
  rfl

/-- Second coordinate of `boxMullerPair`. -/
theorem boxMullerPair_snd (u₁ u₂ : ℝ) :
    (boxMullerPair u₁ u₂).2 = Real.sqrt (-2 * Real.log u₁) * Real.sin (2 * Real.pi * u₂) := by
  rfl

/-- Box–Muller normal sampler `N(μ, σ) = μ + σ √(-2 ln u₁) sin(2π u₂)` (Equation (3),
`main.tex:319-321`). -/
noncomputable def boxMullerSin (μ σ u₁ u₂ : ℝ) : ℝ :=
  μ + σ * Real.sqrt (-2 * Real.log u₁) * Real.sin (2 * Real.pi * u₂)

/-- `boxMullerSin` is the affine image `μ + σ * ·` of the second coordinate of `boxMullerPair`. -/
theorem boxMullerSin_eq_affine_snd (μ σ u₁ u₂ : ℝ) :
    boxMullerSin μ σ u₁ u₂ = μ + σ * (boxMullerPair u₁ u₂).2 := by
  simp [boxMullerSin, boxMullerPair, mul_assoc]

/-- Bounded-fuel execution of the rejection-sampling loop in Algorithm 1 (`algo:basicGen`,
`main.tex:328-345`). Given maximum box dimensions `sp₁, sp₂`, a point generator stream
`genPnt : ℕ → ℕ → ℝ × ℝ` (indexed by accepted count `i` and draw step `t`), and uniform dimension
draws `uW, uH : ℕ → ℝ`, the function inspects `fuel` candidate draws and emits up to `card`
centered boxes for points lying in `unitSquareSet`. -/
noncomputable def basicGenAux (card : ℕ) (sp₁ sp₂ : ℝ) (genPnt : ℕ → ℕ → ℝ × ℝ)
    (uW uH : ℕ → ℝ) : ℕ → ℕ → ℕ → List Box2D → List Box2D
  | 0, _, _, acc => acc.reverse
  | fuel + 1, i, step, acc =>
      if i < card then
        let p := genPnt i step
        @ite (List Box2D) (p ∈ unitSquareSet) (Classical.propDecidable _)
          (let w := uniformSample 0 sp₁ (uW step)
           let h := uniformSample 0 sp₂ (uH step)
           basicGenAux card sp₁ sp₂ genPnt uW uH fuel (i + 1) (step + 1)
             (Box2D.ofCenter p.1 p.2 w h :: acc))
          (basicGenAux card sp₁ sp₂ genPnt uW uH fuel i (step + 1) acc)
      else
        acc.reverse

@[simp]
theorem basicGenAux_zero (card : ℕ) (sp₁ sp₂ : ℝ) (genPnt : ℕ → ℕ → ℝ × ℝ)
    (uW uH : ℕ → ℝ) (i step : ℕ) (acc : List Box2D) :
    basicGenAux card sp₁ sp₂ genPnt uW uH 0 i step acc = acc.reverse := by
  rfl

/-- Step equation for `basicGenAux` when `i < card` and the generated point lies in
`unitSquareSet`. -/
theorem basicGenAux_succ_accept {card fuel i step : ℕ} {sp₁ sp₂ : ℝ}
    {genPnt : ℕ → ℕ → ℝ × ℝ} {uW uH : ℕ → ℝ} {acc : List Box2D}
    (hi : i < card) (hp : genPnt i step ∈ unitSquareSet) :
    basicGenAux card sp₁ sp₂ genPnt uW uH (fuel + 1) i step acc =
      basicGenAux card sp₁ sp₂ genPnt uW uH fuel (i + 1) (step + 1)
        (Box2D.ofCenter (genPnt i step).1 (genPnt i step).2
          (uniformSample 0 sp₁ (uW step)) (uniformSample 0 sp₂ (uH step)) :: acc) := by
  classical
  simp [basicGenAux, hi, hp]

/-- Step equation for `basicGenAux` when `i < card` and the generated point falls outside
`unitSquareSet`. -/
theorem basicGenAux_succ_reject {card fuel i step : ℕ} {sp₁ sp₂ : ℝ}
    {genPnt : ℕ → ℕ → ℝ × ℝ} {uW uH : ℕ → ℝ} {acc : List Box2D}
    (hi : i < card) (hp : genPnt i step ∉ unitSquareSet) :
    basicGenAux card sp₁ sp₂ genPnt uW uH (fuel + 1) i step acc =
      basicGenAux card sp₁ sp₂ genPnt uW uH fuel i (step + 1) acc := by
  classical
  simp [basicGenAux, hi, hp]

/-- Termination equation for `basicGenAux` once `card ≤ i`. -/
theorem basicGenAux_succ_done {card fuel i step : ℕ} {sp₁ sp₂ : ℝ}
    {genPnt : ℕ → ℕ → ℝ × ℝ} {uW uH : ℕ → ℝ} {acc : List Box2D}
    (hi : card ≤ i) :
    basicGenAux card sp₁ sp₂ genPnt uW uH (fuel + 1) i step acc = acc.reverse := by
  simp [basicGenAux, not_lt.mpr hi]

/-- Algorithm 1 (`algo:basicGen`, `main.tex:328-345`) starting from `i = 0`, `step = 0`, and
empty result list. -/
noncomputable def basicGen (card fuel : ℕ) (sp₁ sp₂ : ℝ) (genPnt : ℕ → ℕ → ℝ × ℝ)
    (uW uH : ℕ → ℝ) : List Box2D :=
  basicGenAux card sp₁ sp₂ genPnt uW uH fuel 0 0 []

/-- Unfolding `basicGen` in terms of `basicGenAux`. -/
theorem basicGen_eq_aux (card fuel : ℕ) (sp₁ sp₂ : ℝ) (genPnt : ℕ → ℕ → ℝ × ℝ)
    (uW uH : ℕ → ℝ) :
    basicGen card fuel sp₁ sp₂ genPnt uW uH =
      basicGenAux card sp₁ sp₂ genPnt uW uH fuel 0 0 [] := by
  rfl

/-- The six spatial distribution identifiers `i ∈ [1, 6]` from Section 1 (`main.tex:281`) and
Table 1 (`main.tex:548-564`). -/
inductive DistributionID
  /-- Uniform distribution (ID 1, Section 2.1). -/
  | uniform
  /-- Diagonal distribution (ID 2, Section 2.2). -/
  | diagonal
  /-- Gaussian distribution (ID 3, Section 2.3). -/
  | gaussian
  /-- Sierpinski triangle distribution (ID 4, Section 2.4). -/
  | sierpinski
  /-- Bit distribution (ID 5, Section 2.5). -/
  | bit
  /-- Parcel distribution (ID 6, Section 2.6). -/
  | parcel
  deriving DecidableEq, Repr

namespace DistributionID

/-- Numeric distribution ID in `{1, 2, 3, 4, 5, 6}` (`main.tex:281`). -/
def toNat : DistributionID → ℕ
  | uniform => 1
  | diagonal => 2
  | gaussian => 3
  | sierpinski => 4
  | bit => 5
  | parcel => 6

/-- `toNat` lies in `[1, 6]`. -/
theorem toNat_mem_Icc (id : DistributionID) : 1 ≤ id.toNat ∧ id.toNat ≤ 6 := by
  cases id <;> simp [toNat]

/-- `toNat` is injective across the six distributions. -/
theorem toNat_injective : Function.Injective toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [toNat]

end DistributionID

/-- Two-dimensional affine transformation parameters `(a₁, a₂, a₃, a₄, a₅, a₆)` defining the
homogeneous `3 × 3` matrix of Section 3.1, Equation (6) (`main.tex:513-533`). -/
@[ext]
structure AffineMatrix2D where
  /-- Matrix entry `(1, 1)` (`a₁`). -/
  a₁ : ℝ
  /-- Matrix entry `(1, 2)` (`a₂`). -/
  a₂ : ℝ
  /-- Horizontal translation entry `(1, 3)` (`a₃`). -/
  a₃ : ℝ
  /-- Matrix entry `(2, 1)` (`a₄`). -/
  a₄ : ℝ
  /-- Matrix entry `(2, 2)` (`a₅`). -/
  a₅ : ℝ
  /-- Vertical translation entry `(2, 3)` (`a₆`). -/
  a₆ : ℝ

namespace AffineMatrix2D

/-- The identity affine transformation `(1, 0, 0, 0, 1, 0)` (Table 1, `main.tex:554-563`). -/
def id : AffineMatrix2D :=
  ⟨1, 0, 0, 0, 1, 0⟩

@[simp]
theorem id_a₁ : id.a₁ = 1 := by rfl
@[simp]
theorem id_a₂ : id.a₂ = 0 := by rfl
@[simp]
theorem id_a₃ : id.a₃ = 0 := by rfl
@[simp]
theorem id_a₄ : id.a₄ = 0 := by rfl
@[simp]
theorem id_a₅ : id.a₅ = 1 := by rfl
@[simp]
theorem id_a₆ : id.a₆ = 0 := by rfl

/-- Pointwise action `(x, y) ↦ (a₁ x + a₂ y + a₃, a₄ x + a₅ y + a₆)` (`main.tex:513-531`). -/
def apply (M : AffineMatrix2D) (p : ℝ × ℝ) : ℝ × ℝ :=
  (M.a₁ * p.1 + M.a₂ * p.2 + M.a₃, M.a₄ * p.1 + M.a₅ * p.2 + M.a₆)

/-- Explicit coordinate formula for `AffineMatrix2D.apply`. -/
theorem apply_eq (M : AffineMatrix2D) (p : ℝ × ℝ) :
    M.apply p = (M.a₁ * p.1 + M.a₂ * p.2 + M.a₃, M.a₄ * p.1 + M.a₅ * p.2 + M.a₆) := by
  rfl

@[simp]
theorem id_apply (p : ℝ × ℝ) : id.apply p = p := by
  ext <;> simp [id, apply]

/-- Composition of two 2D affine transformations matching homogeneous matrix multiplication. -/
def comp (M N : AffineMatrix2D) : AffineMatrix2D where
  a₁ := M.a₁ * N.a₁ + M.a₂ * N.a₄
  a₂ := M.a₁ * N.a₂ + M.a₂ * N.a₅
  a₃ := M.a₁ * N.a₃ + M.a₂ * N.a₆ + M.a₃
  a₄ := M.a₄ * N.a₁ + M.a₅ * N.a₄
  a₅ := M.a₄ * N.a₂ + M.a₅ * N.a₅
  a₆ := M.a₄ * N.a₃ + M.a₅ * N.a₆ + M.a₆

@[simp]
theorem comp_a₁ (M N : AffineMatrix2D) : (M.comp N).a₁ = M.a₁ * N.a₁ + M.a₂ * N.a₄ := by rfl
@[simp]
theorem comp_a₂ (M N : AffineMatrix2D) : (M.comp N).a₂ = M.a₁ * N.a₂ + M.a₂ * N.a₅ := by rfl
@[simp]
theorem comp_a₃ (M N : AffineMatrix2D) :
    (M.comp N).a₃ = M.a₁ * N.a₃ + M.a₂ * N.a₆ + M.a₃ := by rfl
@[simp]
theorem comp_a₄ (M N : AffineMatrix2D) : (M.comp N).a₄ = M.a₄ * N.a₁ + M.a₅ * N.a₄ := by rfl
@[simp]
theorem comp_a₅ (M N : AffineMatrix2D) : (M.comp N).a₅ = M.a₄ * N.a₂ + M.a₅ * N.a₅ := by rfl
@[simp]
theorem comp_a₆ (M N : AffineMatrix2D) :
    (M.comp N).a₆ = M.a₄ * N.a₃ + M.a₅ * N.a₆ + M.a₆ := by rfl

/-- Canonical homogeneous `3 × 3` matrix representation of Equation (6) (`main.tex:519-523`). -/
def toHomogeneousMatrix (M : AffineMatrix2D) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => M.a₁
    | ⟨0, _⟩, ⟨1, _⟩ => M.a₂
    | ⟨0, _⟩, ⟨2, _⟩ => M.a₃
    | ⟨1, _⟩, ⟨0, _⟩ => M.a₄
    | ⟨1, _⟩, ⟨1, _⟩ => M.a₅
    | ⟨1, _⟩, ⟨2, _⟩ => M.a₆
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => 0
    | ⟨2, _⟩, ⟨2, _⟩ => 1

/-- Entry lookup for `toHomogeneousMatrix`. -/
@[simp]
theorem toHomogeneousMatrix_zero_zero (M : AffineMatrix2D) :
    M.toHomogeneousMatrix 0 0 = M.a₁ := by rfl

@[simp]
theorem toHomogeneousMatrix_zero_one (M : AffineMatrix2D) :
    M.toHomogeneousMatrix 0 1 = M.a₂ := by rfl

@[simp]
theorem toHomogeneousMatrix_zero_two (M : AffineMatrix2D) :
    M.toHomogeneousMatrix 0 2 = M.a₃ := by rfl

@[simp]
theorem toHomogeneousMatrix_one_zero (M : AffineMatrix2D) :
    M.toHomogeneousMatrix 1 0 = M.a₄ := by rfl

@[simp]
theorem toHomogeneousMatrix_one_one (M : AffineMatrix2D) :
    M.toHomogeneousMatrix 1 1 = M.a₅ := by rfl

@[simp]
theorem toHomogeneousMatrix_one_two (M : AffineMatrix2D) :
    M.toHomogeneousMatrix 1 2 = M.a₆ := by rfl

@[simp]
theorem toHomogeneousMatrix_two_zero (M : AffineMatrix2D) :
    M.toHomogeneousMatrix 2 0 = 0 := by rfl

@[simp]
theorem toHomogeneousMatrix_two_one (M : AffineMatrix2D) :
    M.toHomogeneousMatrix 2 1 = 0 := by rfl

@[simp]
theorem toHomogeneousMatrix_two_two (M : AffineMatrix2D) :
    M.toHomogeneousMatrix 2 2 = 1 := by rfl

/-- Linear part of a 2D affine transformation as an `ℝ`-linear map `ℝ × ℝ →ₗ[ℝ] ℝ × ℝ`. -/
def linearPart (M : AffineMatrix2D) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (M.a₁ * p.1 + M.a₂ * p.2, M.a₄ * p.1 + M.a₅ * p.2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring

/-- Canonical Mathlib `AffineMap ℝ (ℝ × ℝ) (ℝ × ℝ)` associated to an `AffineMatrix2D`. -/
def toAffineMap (M : AffineMatrix2D) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun := M.apply
  linear := M.linearPart
  map_vadd' p v := by
    ext <;> simp [apply, linearPart] <;> ring

@[simp]
theorem toAffineMap_apply (M : AffineMatrix2D) (p : ℝ × ℝ) : M.toAffineMap p = M.apply p := by
  rfl

end AffineMatrix2D

/-- Distribution-specific parameter payload for the six generators in Section 2 and Table 1
(`main.tex:302, 548-564`). -/
inductive SpecificParams
  /-- Uniform distribution: maximum box width `sp₁` and height `sp₂` (`main.tex:351`). -/
  | uniform (sp₁ sp₂ : ℝ)
  /-- Diagonal distribution: `sp₁, sp₂`, on-diagonal ratio `perc`, buffer `buf`
  (`main.tex:372`). -/
  | diagonal (sp₁ sp₂ perc buf : ℝ)
  /-- Gaussian distribution: maximum box width `sp₁` and height `sp₂` (`main.tex:394`). -/
  | gaussian (sp₁ sp₂ : ℝ)
  /-- Sierpinski triangle distribution: maximum box width `sp₁` and height `sp₂`
  (`main.tex:406`). -/
  | sierpinski (sp₁ sp₂ : ℝ)
  /-- Bit distribution: `sp₁, sp₂`, bit probability `p`, binary precision `digits`
  (`main.tex:437`). -/
  | bit (sp₁ sp₂ p : ℝ) (digits : ℕ)
  /-- Parcel distribution: minimum split ratio `r` and dithering parameter `dither`
  (`main.tex:463-467`). -/
  | parcel (r dither : ℝ)

namespace SpecificParams

/-- The distribution ID determined by a `SpecificParams` value. -/
def distID : SpecificParams → DistributionID
  | uniform _ _ => .uniform
  | diagonal _ _ _ _ => .diagonal
  | gaussian _ _ => .gaussian
  | sierpinski _ _ => .sierpinski
  | bit _ _ _ _ => .bit
  | parcel _ _ => .parcel

/-- Domain validity predicate for distribution-specific parameters (`main.tex:324-467`). -/
def Valid : SpecificParams → Prop
  | uniform sp₁ sp₂ => 0 ≤ sp₁ ∧ 0 ≤ sp₂
  | diagonal sp₁ sp₂ perc buf =>
      0 ≤ sp₁ ∧ 0 ≤ sp₂ ∧ 0 ≤ perc ∧ perc ≤ 1 ∧ 0 ≤ buf ∧ buf ≤ 1
  | gaussian sp₁ sp₂ => 0 ≤ sp₁ ∧ 0 ≤ sp₂
  | sierpinski sp₁ sp₂ => 0 ≤ sp₁ ∧ 0 ≤ sp₂
  | bit sp₁ sp₂ p _ => 0 ≤ sp₁ ∧ 0 ≤ sp₂ ∧ 0 ≤ p ∧ p ≤ 1
  | parcel r dither => 0 ≤ r ∧ r ≤ 1 / 2 ∧ 0 ≤ dither ∧ dither ≤ 1

/-- Unfolding `Valid` on `SpecificParams.uniform`. -/
theorem valid_uniform_iff (sp₁ sp₂ : ℝ) :
    (uniform sp₁ sp₂).Valid ↔ 0 ≤ sp₁ ∧ 0 ≤ sp₂ := by rfl

/-- Unfolding `Valid` on `SpecificParams.diagonal`. -/
theorem valid_diagonal_iff (sp₁ sp₂ perc buf : ℝ) :
    (diagonal sp₁ sp₂ perc buf).Valid ↔
      0 ≤ sp₁ ∧ 0 ≤ sp₂ ∧ 0 ≤ perc ∧ perc ≤ 1 ∧ 0 ≤ buf ∧ buf ≤ 1 := by rfl

/-- Unfolding `Valid` on `SpecificParams.gaussian`. -/
theorem valid_gaussian_iff (sp₁ sp₂ : ℝ) :
    (gaussian sp₁ sp₂).Valid ↔ 0 ≤ sp₁ ∧ 0 ≤ sp₂ := by rfl

/-- Unfolding `Valid` on `SpecificParams.sierpinski`. -/
theorem valid_sierpinski_iff (sp₁ sp₂ : ℝ) :
    (sierpinski sp₁ sp₂).Valid ↔ 0 ≤ sp₁ ∧ 0 ≤ sp₂ := by rfl

/-- Unfolding `Valid` on `SpecificParams.bit`. -/
theorem valid_bit_iff (sp₁ sp₂ p : ℝ) (digits : ℕ) :
    (bit sp₁ sp₂ p digits).Valid ↔ 0 ≤ sp₁ ∧ 0 ≤ sp₂ ∧ 0 ≤ p ∧ p ≤ 1 := by rfl

/-- Unfolding `Valid` on `SpecificParams.parcel`. -/
theorem valid_parcel_iff (r dither : ℝ) :
    (parcel r dither).Valid ↔ 0 ≤ r ∧ r ≤ 1 / 2 ∧ 0 ≤ dither ∧ dither ≤ 1 := by rfl

end SpecificParams

/-- Descriptor vector uniquely identifying a simple synthetic spatial dataset (Section 1,
`main.tex:280-285`, and Section 3.3, `main.tex:566-569`). -/
@[ext]
structure SimpleDatasetDescriptor where
  /-- Dataset cardinality `card` (`main.tex:302`). -/
  card : ℕ
  /-- Ambient spatial dimension `d` (`main.tex:302`, `d = 2` for the 2D generators). -/
  dim : ℕ
  /-- Distribution-specific parameter payload (also encoding the distribution ID `i ∈ [1, 6]`). -/
  params : SpecificParams
  /-- Post-generation affine transformation matrix (`main.tex:283, 513-533`). -/
  affine : AffineMatrix2D

namespace SimpleDatasetDescriptor

/-- The distribution ID `i ∈ [1, 6]` of a simple dataset descriptor. -/
def distID (desc : SimpleDatasetDescriptor) : DistributionID :=
  desc.params.distID

/-- Validity of a 2D simple dataset descriptor. -/
def Valid2D (desc : SimpleDatasetDescriptor) : Prop :=
  desc.dim = 2 ∧ desc.params.Valid

/-- Characterization of `SimpleDatasetDescriptor.Valid2D`. -/
theorem valid2D_iff (desc : SimpleDatasetDescriptor) :
    desc.Valid2D ↔ desc.dim = 2 ∧ desc.params.Valid := by
  rfl

end SimpleDatasetDescriptor

/-- Descriptor of a compound dataset obtained by concatenating simple dataset descriptors
(Section 1, `main.tex:288`, and Section 3.2, `main.tex:535-544`). -/
abbrev CompoundDatasetDescriptor := List SimpleDatasetDescriptor

end Papers.arxiv_2107_08297
