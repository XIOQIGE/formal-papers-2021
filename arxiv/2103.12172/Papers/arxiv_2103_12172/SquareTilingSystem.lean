module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2103_12172.TransmissionFoundations

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.LDL
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Congruent Square Tilings, Economy QR Least Squares, and Complexity Bounds

This module formalizes under standard Lean axioms the multi-subdomain geometric framework,
economy QR linear least-squares solver, and algorithmic complexity bounds for the non-iterative
Method of Difference Potentials (MDP) domain decomposition algorithm of North, Tsynkov, and Turkel
(`arXiv:2103.12172v1`):

1. **Congruent square tilings, exterior/interface partition, and canonical benchmark domains**:
   `SquareSide` (`bottom`, `right`, `top`, `left`), outward unit normals (`sideNormal`), lattice
   neighbor steps (`sideStep`), `SquareTiling N` parameterized by an injective grid center map
   `Fin N ↪ ℤ × ℤ`, non-overlapping disjointness of open subdomains (`tileOpenRect`), shared full
   edge segments (`tileEdgeSeg`) between adjacent tiles, exterior boundary vs. interface edge
   partition (`exteriorEdges`, `interfaceEdges`), fixed-point-free involution
   (`interfacePartnerEquiv`) proving `Even (interfaceEdges T).card` and the invariant `4 N M^*`
   total boundary-plus-interface equation count, interior cross-points (`isCrossPoint`), and
   instantiations of the four paper domains (`twoSquareTiling`, `ductTiling`, `squareGridTiling`,
   and `blockLTiling`).
2. **Economy QR factorization and unique Euclidean least-squares solver**:
   `IsEconomyQR` for full-column-rank complex matrices `A : Matrix m p ℂ` (`A = Q * R`,
   `Qᴴ * Q = 1`, `R.IsUpperTriangular`, `IsUnit R`), constructive existence from positive-definite
   normal matrices `Aᴴ * A` via LDL normalization, and equivalence of
   `qrLeastSquaresSolve Q R F := R⁻¹ *ᵥ (Qᴴ *ᵥ F)` with the unique Euclidean least-squares
   minimizer `Matrix.IsLeastSquaresSol`.
3. **Algorithmic operation counts and asymptotic complexity bounds**:
   arithmetic cost profiles for single/multi-wavenumber precomputation of `Q^{(i,*,*)}`, runtime
   auxiliary problem solves, thin Householder QR factorization, QR backsolve, and the uniform
   two-sided square-domain sandwich comparing global FFT, MDP runtime, and global dense LU.

## Main declarations

* `Papers.arxiv_2103_12172.SquareSide`, `SquareSide.opposite`, `sideNormal`, `sideStep`,
  `SquareTiling`, `tileOpenRect`, `tileClosedRect`, `tileEdgeSeg`, `exteriorEdges`,
  `interfaceEdges`, `interfacePartnerEquiv`, `isCrossPoint`, `twoSquareTiling`, `ductTiling`,
  `squareGridTiling`, `blockLTiling`: congruent square tilings, edge partitions, fixed-point-free
  interface pairing, equation-count invariance, cross-points, and canonical domain geometries.
* `Papers.arxiv_2103_12172.IsEconomyQR`, `exists_isEconomyQR`, `qrLeastSquaresSolve`,
  `isLeastSquaresSol_qrLeastSquaresSolve`, `isLeastSquaresSol_iff_eq_qrLeastSquaresSolve`,
  `qrLeastSquaresSolve_eq_of_mulVec_eq`: economy QR existence and unique Euclidean least-squares
  characterization.
* `Papers.arxiv_2103_12172.auxSolveCost`, `singleQBuildCost`, `allQBuildCost`,
  `runtimeAuxCost`, `householderThinQRCost`, `qrBacksolveCost`, `mdpTotalRuntimeCost`,
  `globalFFTCost`, `globalDenseLUCost`, `householderThinQRCost_le`,
  `householderThinQRCost_isBigO_n`, `householderThinQRCost_isBigO_N_cube`,
  `qrBacksolveCost_isBigO_N_sq_n`, `globalFFTCost_le_mdpModelRate`,
  `mdpModelRate_le_globalDenseLUCost`: cost functions, `IsBigO` scalings, and the uniform
  square-domain FFT–MDP–LU sandwich.

## Source correspondence

`EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
* ``, `` (lines 653–662).
* ``, `` (lines 834–858).
* `` (lines 866–894).
* `` (lines 903–911).
* `` (`Tables 3–6, 9–11`, lines 922, 981–1066, 1171–1216).
* ``, `` (lines 1218–1248).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2103_12172

/-! ### Part 1: Congruent Square Tilings, Exterior/Interface Partition, and Canonical Domains -/

/-- The four sides of an axis-aligned square subdomain, ordered as bottom, right, top, left. -/
inductive SquareSide : Type
  | bottom
  | right
  | top
  | left
  deriving DecidableEq, Repr

namespace SquareSide

/-- Canonical equivalence between `SquareSide` and `Fin 4`. -/
def toFin4Equiv : SquareSide ≃ Fin 4 where
  toFun s := match s with
    | .bottom => 0
    | .right => 1
    | .top => 2
    | .left => 3
  invFun i := match i with
    | ⟨0, _⟩ => .bottom
    | ⟨1, _⟩ => .right
    | ⟨2, _⟩ => .top
    | ⟨3, _⟩ => .left
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite type instance for `SquareSide`. -/
scoped instance : Fintype SquareSide := Fintype.ofEquiv (Fin 4) toFin4Equiv.symm

/-- Cardinality of `SquareSide` is `4`. -/
@[simp, grind =]
theorem card_squareSide : Fintype.card SquareSide = 4 := by decide

/-- Opposite side of a square across an interface edge. -/
def opposite : SquareSide → SquareSide
  | .bottom => .top
  | .right => .left
  | .top => .bottom
  | .left => .right

/-- Definitional unfolding of `SquareSide.opposite`. -/
theorem opposite_def (s : SquareSide) :
    s.opposite = match s with
      | .bottom => .top
      | .right => .left
      | .top => .bottom
      | .left => .right := by
  cases s <;> rfl

/-- `SquareSide.opposite` is an involution. -/
@[simp, grind =]
theorem opposite_opposite (s : SquareSide) : s.opposite.opposite = s := by
  cases s <;> rfl

/-- `SquareSide.opposite` has no fixed points. -/
theorem opposite_ne (s : SquareSide) : s.opposite ≠ s := by
  cases s <;> decide

/-- Outward unit normal vector of a square side in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sideNormal : SquareSide → EuclideanSpace ℝ (Fin 2)
  | .bottom => -e₂
  | .right => e₁
  | .top => e₂
  | .left => -e₁

/-- Definitional unfolding of `sideNormal`. -/
theorem sideNormal_def (s : SquareSide) :
    sideNormal s = match s with
      | .bottom => -e₂
      | .right => e₁
      | .top => e₂
      | .left => -e₁ := by
  cases s <;> rfl

/-- Opposite sides carry opposite outward unit normals. -/
@[simp, grind =]
theorem sideNormal_opposite (s : SquareSide) : sideNormal s.opposite = -sideNormal s := by
  cases s <;> simp [sideNormal, opposite]

/-- Unit Euclidean norm of every `sideNormal`. -/
@[simp, grind =]
theorem norm_sideNormal (s : SquareSide) : ‖sideNormal s‖ = 1 := by
  cases s <;> simp [sideNormal]

/-- Integer grid step from a tile center to the neighboring tile across side `s`. -/
def sideStep : SquareSide → ℤ × ℤ
  | .bottom => (0, -1)
  | .right => (1, 0)
  | .top => (0, 1)
  | .left => (-1, 0)

/-- Definitional unfolding of `sideStep`. -/
theorem sideStep_def (s : SquareSide) :
    sideStep s = match s with
      | .bottom => (0, -1)
      | .right => (1, 0)
      | .top => (0, 1)
      | .left => (-1, 0) := by
  cases s <;> rfl

/-- Opposite sides have opposite integer lattice steps. -/
@[simp, grind =]
theorem sideStep_opposite (s : SquareSide) : sideStep s.opposite = -sideStep s := by
  cases s <;> simp [sideStep, opposite]

/-- Every `sideStep` is nonzero. -/
theorem sideStep_ne_zero (s : SquareSide) : sideStep s ≠ 0 := by
  cases s <;> decide

end SquareSide

open SquareSide

/-- A non-overlapping decomposition into `N` congruent `2 × 2` axis-aligned square subdomains
placed on the even integer center grid `(2 p, 2 q)` (so center `(0, 0)` represents `(-1, 1)²`). -/
structure SquareTiling (N : ℕ) where
  /-- Injective map assigning each tile index `i : Fin N` to its integer lattice center `(p, q)`
  corresponding to physical square center `(2 p, 2 q)`. -/
  centerGrid : Fin N ↪ ℤ × ℤ

/-- Extensionality for `SquareTiling`. -/
@[ext]
theorem SquareTiling.ext {N : ℕ} {T₁ T₂ : SquareTiling N}
    (h : ∀ i, T₁.centerGrid i = T₂.centerGrid i) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; ext1 i; exact h i

/-- Open square subdomain `Ω_i = (2 p - 1, 2 p + 1) × (2 q - 1, 2 q + 1)` of tile `i`. -/
def tileOpenRect {N : ℕ} (T : SquareTiling N) (i : Fin N) : Set (EuclideanSpace ℝ (Fin 2)) :=
  let c := T.centerGrid i
  openRect (2 * (c.1 : ℝ) - 1) (2 * (c.1 : ℝ) + 1)
    (2 * (c.2 : ℝ) - 1) (2 * (c.2 : ℝ) + 1)

/-- Definitional unfolding of `tileOpenRect`. -/
theorem tileOpenRect_def {N : ℕ} (T : SquareTiling N) (i : Fin N) :
    tileOpenRect T i =
      let c := T.centerGrid i
      openRect (2 * (c.1 : ℝ) - 1) (2 * (c.1 : ℝ) + 1)
        (2 * (c.2 : ℝ) - 1) (2 * (c.2 : ℝ) + 1) := rfl

/-- Membership characterization for `tileOpenRect`. -/
@[simp, grind =]
theorem mem_tileOpenRect {N : ℕ} (T : SquareTiling N) (i : Fin N)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ tileOpenRect T i ↔
      2 * ((T.centerGrid i).1 : ℝ) - 1 < p 0 ∧ p 0 < 2 * ((T.centerGrid i).1 : ℝ) + 1 ∧
      2 * ((T.centerGrid i).2 : ℝ) - 1 < p 1 ∧ p 1 < 2 * ((T.centerGrid i).2 : ℝ) + 1 :=
  Iff.rfl

/-- Closed square subdomain `overline{Ω_i} = [2 p - 1, 2 p + 1] × [2 q - 1, 2 q + 1]`. -/
def tileClosedRect {N : ℕ} (T : SquareTiling N) (i : Fin N) : Set (EuclideanSpace ℝ (Fin 2)) :=
  let c := T.centerGrid i
  closedRect (2 * (c.1 : ℝ) - 1) (2 * (c.1 : ℝ) + 1)
    (2 * (c.2 : ℝ) - 1) (2 * (c.2 : ℝ) + 1)

/-- Definitional unfolding of `tileClosedRect`. -/
theorem tileClosedRect_def {N : ℕ} (T : SquareTiling N) (i : Fin N) :
    tileClosedRect T i =
      let c := T.centerGrid i
      closedRect (2 * (c.1 : ℝ) - 1) (2 * (c.1 : ℝ) + 1)
        (2 * (c.2 : ℝ) - 1) (2 * (c.2 : ℝ) + 1) := rfl

/-- Membership characterization for `tileClosedRect`. -/
@[simp, grind =]
theorem mem_tileClosedRect {N : ℕ} (T : SquareTiling N) (i : Fin N)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ tileClosedRect T i ↔
      2 * ((T.centerGrid i).1 : ℝ) - 1 ≤ p 0 ∧ p 0 ≤ 2 * ((T.centerGrid i).1 : ℝ) + 1 ∧
      2 * ((T.centerGrid i).2 : ℝ) - 1 ≤ p 1 ∧ p 1 ≤ 2 * ((T.centerGrid i).2 : ℝ) + 1 :=
  Iff.rfl

/-- A tile centered at `(0, 0)` has `baseSquare = (-1, 1)²` as its open subdomain. -/
theorem tileOpenRect_eq_baseSquare {N : ℕ} (T : SquareTiling N) {i : Fin N}
    (hi : T.centerGrid i = (0, 0)) :
    tileOpenRect T i = baseSquare := by
  ext p
  simp [hi, baseSquare_def]

/-- Geometric edge segment `Γ^{(i, s)}` of side `s` of tile `i`. -/
def tileEdgeSeg {N : ℕ} (T : SquareTiling N) (i : Fin N) (s : SquareSide) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  let c := T.centerGrid i
  let x₀ : ℝ := 2 * (c.1 : ℝ) - 1
  let x₁ : ℝ := 2 * (c.1 : ℝ) + 1
  let y₀ : ℝ := 2 * (c.2 : ℝ) - 1
  let y₁ : ℝ := 2 * (c.2 : ℝ) + 1
  match s with
  | .bottom => {p | p 1 = y₀ ∧ x₀ ≤ p 0 ∧ p 0 ≤ x₁}
  | .right => interfaceSeg x₁ y₀ y₁
  | .top => {p | p 1 = y₁ ∧ x₀ ≤ p 0 ∧ p 0 ≤ x₁}
  | .left => interfaceSeg x₀ y₀ y₁

/-- Definitional unfolding of `tileEdgeSeg`. -/
theorem tileEdgeSeg_def {N : ℕ} (T : SquareTiling N) (i : Fin N) (s : SquareSide) :
    tileEdgeSeg T i s =
      let c := T.centerGrid i
      let x₀ : ℝ := 2 * (c.1 : ℝ) - 1
      let x₁ : ℝ := 2 * (c.1 : ℝ) + 1
      let y₀ : ℝ := 2 * (c.2 : ℝ) - 1
      let y₁ : ℝ := 2 * (c.2 : ℝ) + 1
      match s with
      | .bottom => {p | p 1 = y₀ ∧ x₀ ≤ p 0 ∧ p 0 ≤ x₁}
      | .right => interfaceSeg x₁ y₀ y₁
      | .top => {p | p 1 = y₁ ∧ x₀ ≤ p 0 ∧ p 0 ≤ x₁}
      | .left => interfaceSeg x₀ y₀ y₁ := rfl

/-- Every geometric edge segment `tileEdgeSeg T i s` lies inside `tileClosedRect T i`. -/
theorem tileEdgeSeg_subset_tileClosedRect {N : ℕ} (T : SquareTiling N) (i : Fin N)
    (s : SquareSide) :
    tileEdgeSeg T i s ⊆ tileClosedRect T i := by
  intro p hp
  cases s <;> simp only [tileEdgeSeg_def, mem_interfaceSeg, Set.mem_ofPred_eq] at hp
  · exact ⟨hp.2.1, hp.2.2, by linarith [hp.1], by linarith [hp.1]⟩
  · exact ⟨by linarith [hp.1], by linarith [hp.1], hp.2.1, hp.2.2⟩
  · exact ⟨hp.2.1, hp.2.2, by linarith [hp.1], by linarith [hp.1]⟩
  · exact ⟨by linarith [hp.1], by linarith [hp.1], hp.2.1, hp.2.2⟩

/-- Every open square subdomain is non-overlapping with every distinct tile's open subdomain. -/
theorem disjoint_tileOpenRect {N : ℕ} (T : SquareTiling N) {i j : Fin N} (hij : i ≠ j) :
    Disjoint (tileOpenRect T i) (tileOpenRect T j) := by
  rw [Set.disjoint_left]
  intro p hpi hpj
  have hne : T.centerGrid i ≠ T.centerGrid j := fun heq ↦ hij (T.centerGrid.injective heq)
  have hc1 : (T.centerGrid i).1 ≠ (T.centerGrid j).1 ∨
      (T.centerGrid i).2 ≠ (T.centerGrid j).2 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 h.2)
  rcases hc1 with hx | hy
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hle : (T.centerGrid i).1 + 1 ≤ (T.centerGrid j).1 := hlt
      have hreal : (2 * ((T.centerGrid i).1 : ℝ) + 1) ≤ 2 * ((T.centerGrid j).1 : ℝ) - 1 := by
        exact_mod_cast (by omega : 2 * (T.centerGrid i).1 + 1 ≤ 2 * (T.centerGrid j).1 - 1)
      linarith [hpi.2.1, hpj.1]
    · have hle : (T.centerGrid j).1 + 1 ≤ (T.centerGrid i).1 := hgt
      have hreal : (2 * ((T.centerGrid j).1 : ℝ) + 1) ≤ 2 * ((T.centerGrid i).1 : ℝ) - 1 := by
        exact_mod_cast (by omega : 2 * (T.centerGrid j).1 + 1 ≤ 2 * (T.centerGrid i).1 - 1)
      linarith [hpj.2.1, hpi.1]
  · rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hle : (T.centerGrid i).2 + 1 ≤ (T.centerGrid j).2 := hlt
      have hreal : (2 * ((T.centerGrid i).2 : ℝ) + 1) ≤ 2 * ((T.centerGrid j).2 : ℝ) - 1 := by
        exact_mod_cast (by omega : 2 * (T.centerGrid i).2 + 1 ≤ 2 * (T.centerGrid j).2 - 1)
      linarith [hpi.2.2.2, hpj.2.2.1]
    · have hle : (T.centerGrid j).2 + 1 ≤ (T.centerGrid i).2 := hgt
      have hreal : (2 * ((T.centerGrid j).2 : ℝ) + 1) ≤ 2 * ((T.centerGrid i).2 : ℝ) - 1 := by
        exact_mod_cast (by omega : 2 * (T.centerGrid j).2 + 1 ≤ 2 * (T.centerGrid i).2 - 1)
      linarith [hpj.2.2.2, hpi.2.2.1]

/-- Adjacent tiles `centerGrid j = centerGrid i + sideStep s` share the exact full edge
segment along side `s` of `i` and side `s.opposite` of `j`. -/
theorem tileEdgeSeg_eq_of_neighbor {N : ℕ} (T : SquareTiling N) {i j : Fin N} {s : SquareSide}
    (h : T.centerGrid j = T.centerGrid i + sideStep s) :
    tileEdgeSeg T i s = tileEdgeSeg T j s.opposite := by
  have hx : (T.centerGrid j).1 = (T.centerGrid i).1 + (sideStep s).1 := congrArg Prod.fst h
  have hy : (T.centerGrid j).2 = (T.centerGrid i).2 + (sideStep s).2 := congrArg Prod.snd h
  ext p
  cases s <;>
    simp only [tileEdgeSeg_def, opposite_def, sideStep_def] at hx hy ⊢ <;>
    simp only [mem_interfaceSeg, Set.mem_ofPred_eq]
  · have hyr : ((T.centerGrid j).2 : ℝ) = ((T.centerGrid i).2 : ℝ) - 1 := by
      exact_mod_cast hy
    have hxr : ((T.centerGrid j).1 : ℝ) = ((T.centerGrid i).1 : ℝ) := by
      exact_mod_cast (by omega : (T.centerGrid j).1 = (T.centerGrid i).1)
    rw [hxr, hyr]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, h3⟩
  · have hxr : ((T.centerGrid j).1 : ℝ) = ((T.centerGrid i).1 : ℝ) + 1 := by
      exact_mod_cast hx
    have hyr : ((T.centerGrid j).2 : ℝ) = ((T.centerGrid i).2 : ℝ) := by
      exact_mod_cast (by omega : (T.centerGrid j).2 = (T.centerGrid i).2)
    rw [hxr, hyr]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, h3⟩
  · have hyr : ((T.centerGrid j).2 : ℝ) = ((T.centerGrid i).2 : ℝ) + 1 := by
      exact_mod_cast hy
    have hxr : ((T.centerGrid j).1 : ℝ) = ((T.centerGrid i).1 : ℝ) := by
      exact_mod_cast (by omega : (T.centerGrid j).1 = (T.centerGrid i).1)
    rw [hxr, hyr]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, h3⟩
  · have hxr : ((T.centerGrid j).1 : ℝ) = ((T.centerGrid i).1 : ℝ) - 1 := by
      exact_mod_cast hx
    have hyr : ((T.centerGrid j).2 : ℝ) = ((T.centerGrid i).2 : ℝ) := by
      exact_mod_cast (by omega : (T.centerGrid j).2 = (T.centerGrid i).2)
    rw [hxr, hyr]; constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, h2, h3⟩

/-- Boolean predicate checking whether side `(i, s)` has no neighboring tile in `T`. -/
def isExteriorEdge {N : ℕ} (T : SquareTiling N) (e : Fin N × SquareSide) : Bool :=
  decide (∀ j : Fin N, T.centerGrid j ≠ T.centerGrid e.1 + sideStep e.2)

/-- Exterior boundary index set `B = {(i, s) | neighbor not in T}` for a square tiling `T`. -/
def exteriorEdges {N : ℕ} (T : SquareTiling N) : Finset (Fin N × SquareSide) :=
  Finset.univ.filter fun e ↦ ∀ j : Fin N, T.centerGrid j ≠ T.centerGrid e.1 + sideStep e.2

/-- Complement `B^\complement` of interface edge indices for a square tiling `T`. -/
def interfaceEdges {N : ℕ} (T : SquareTiling N) : Finset (Fin N × SquareSide) :=
  (exteriorEdges T)ᶜ

/-- Definitional unfolding of `interfaceEdges`. -/
theorem interfaceEdges_def {N : ℕ} (T : SquareTiling N) :
    interfaceEdges T = (exteriorEdges T)ᶜ := rfl

/-- Membership characterization for `exteriorEdges`. -/
@[simp, grind =]
theorem mem_exteriorEdges {N : ℕ} (T : SquareTiling N) (e : Fin N × SquareSide) :
    e ∈ exteriorEdges T ↔ ∀ j : Fin N, T.centerGrid j ≠ T.centerGrid e.1 + sideStep e.2 := by
  simp [exteriorEdges]

/-- Complement equivalence between `interfaceEdges` and `exteriorEdges`. -/
theorem mem_interfaceEdges_iff_notMem_exteriorEdges {N : ℕ} (T : SquareTiling N)
    (e : Fin N × SquareSide) :
    e ∈ interfaceEdges T ↔ e ∉ exteriorEdges T := by
  simp [interfaceEdges]

/-- Membership characterization for `interfaceEdges`. -/
@[simp, grind =]
theorem mem_interfaceEdges {N : ℕ} (T : SquareTiling N) (e : Fin N × SquareSide) :
    e ∈ interfaceEdges T ↔ ∃ j : Fin N, T.centerGrid j = T.centerGrid e.1 + sideStep e.2 := by
  simp [interfaceEdges, exteriorEdges]

/-- Open interior of geometric edge segment `Γ^{(i, s)}` excluding its two endpoints. -/
def tileEdgeInterior {N : ℕ} (T : SquareTiling N) (i : Fin N) (s : SquareSide) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  let c := T.centerGrid i
  let x₀ : ℝ := 2 * (c.1 : ℝ) - 1
  let x₁ : ℝ := 2 * (c.1 : ℝ) + 1
  let y₀ : ℝ := 2 * (c.2 : ℝ) - 1
  let y₁ : ℝ := 2 * (c.2 : ℝ) + 1
  match s with
  | .bottom => {p | p 1 = y₀ ∧ x₀ < p 0 ∧ p 0 < x₁}
  | .right => {p | p 0 = x₁ ∧ y₀ < p 1 ∧ p 1 < y₁}
  | .top => {p | p 1 = y₁ ∧ x₀ < p 0 ∧ p 0 < x₁}
  | .left => {p | p 0 = x₀ ∧ y₀ < p 1 ∧ p 1 < y₁}

/-- Definitional unfolding of `tileEdgeInterior`. -/
theorem tileEdgeInterior_def {N : ℕ} (T : SquareTiling N) (i : Fin N) (s : SquareSide) :
    tileEdgeInterior T i s =
      let c := T.centerGrid i
      let x₀ : ℝ := 2 * (c.1 : ℝ) - 1
      let x₁ : ℝ := 2 * (c.1 : ℝ) + 1
      let y₀ : ℝ := 2 * (c.2 : ℝ) - 1
      let y₁ : ℝ := 2 * (c.2 : ℝ) + 1
      match s with
      | .bottom => {p | p 1 = y₀ ∧ x₀ < p 0 ∧ p 0 < x₁}
      | .right => {p | p 0 = x₁ ∧ y₀ < p 1 ∧ p 1 < y₁}
      | .top => {p | p 1 = y₁ ∧ x₀ < p 0 ∧ p 0 < x₁}
      | .left => {p | p 0 = x₀ ∧ y₀ < p 1 ∧ p 1 < y₁} := rfl

/-- The open edge interior `tileEdgeInterior T i s` is included in `tileEdgeSeg T i s` and its
closure equals `tileEdgeSeg T i s`. -/
theorem tileEdgeInterior_subset_tileEdgeSeg {N : ℕ} (T : SquareTiling N) (i : Fin N)
    (s : SquareSide) :
    tileEdgeInterior T i s ⊆ tileEdgeSeg T i s := by
  intro p hp
  cases s <;>
    simp only [tileEdgeInterior_def, tileEdgeSeg_def, mem_interfaceSeg, Set.mem_ofPred_eq]
      at hp ⊢ <;>
    exact ⟨hp.1, hp.2.1.le, hp.2.2.le⟩

/-- Geometric justification of `exteriorEdges`: if `(i, s) ∈ exteriorEdges T`, then the open edge
interior `tileEdgeInterior T i s` is disjoint from every other tile `k ≠ i` and lies on the
topological frontier `frontier (⋃ k, tileClosedRect T k)` of the combined closed domain (so
`tileEdgeSeg T i s ⊆ frontier (⋃ k, tileClosedRect T k)` holds by closedness of the frontier). -/
theorem tileEdgeInterior_subset_frontier_of_mem_exteriorEdges {N : ℕ} (T : SquareTiling N)
    {i : Fin N} {s : SquareSide} (he : (i, s) ∈ exteriorEdges T) :
    tileEdgeInterior T i s ⊆ frontier (⋃ k : Fin N, tileClosedRect T k) := by
  have hmem_ext := (mem_exteriorEdges T (i, s)).mp he
  intro p hp
  have hp_in_union : p ∈ ⋃ k : Fin N, tileClosedRect T k :=
    Set.mem_iUnion.mpr ⟨i, tileEdgeSeg_subset_tileClosedRect T i s
      (tileEdgeInterior_subset_tileEdgeSeg T i s hp)⟩
  have hclosed_union : IsClosed (⋃ k : Fin N, tileClosedRect T k) :=
    isClosed_iUnion_of_finite fun k ↦ isClosed_closedRect _ _ _ _
  rw [frontier, hclosed_union.closure_eq]
  refine ⟨hp_in_union, fun hp_int ↦ ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp_int
  obtain ⟨δ, hδ, hball⟩ := hp_int
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
  have ht_lt : t < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  let q : EuclideanSpace ℝ (Fin 2) := p + t • sideNormal s
  have hdist : dist q p < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
      norm_sideNormal, mul_one]
    exact ht_lt
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hball hdist)
  have hkx := hk.1
  have hkx' := hk.2.1
  have hky := hk.2.2.1
  have hky' := hk.2.2.2
  have hstep : T.centerGrid k = T.centerGrid i + sideStep s := by
    cases s <;>
      simp only [tileEdgeInterior_def, Set.mem_ofPred_eq] at hp <;>
      simp only [q, sideNormal_def, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul, e₁_apply_zero, e₁_apply_one, e₂_apply_zero, e₂_apply_one, mul_zero,
        mul_one, mul_neg, add_zero] at hkx hkx' hky hky'
    · have hdx1 : 2 * (T.centerGrid k).1 - 1 < 2 * (T.centerGrid i).1 + 1 := by
        exact_mod_cast (by linarith [hp.2.2] :
          (2 * ((T.centerGrid k).1 : ℝ) - 1 < 2 * ((T.centerGrid i).1 : ℝ) + 1))
      have hdx2 : 2 * (T.centerGrid i).1 - 1 < 2 * (T.centerGrid k).1 + 1 := by
        exact_mod_cast (by linarith [hp.2.1] :
          (2 * ((T.centerGrid i).1 : ℝ) - 1 < 2 * ((T.centerGrid k).1 : ℝ) + 1))
      have hdy1 : 2 * (T.centerGrid k).2 - 1 < 2 * (T.centerGrid i).2 - 1 := by
        exact_mod_cast (by linarith [hp.1] :
          (2 * ((T.centerGrid k).2 : ℝ) - 1 < 2 * ((T.centerGrid i).2 : ℝ) - 1))
      have hdy2 : 2 * (T.centerGrid i).2 - 2 < 2 * (T.centerGrid k).2 + 1 := by
        exact_mod_cast (by linarith [hp.1] :
          (2 * ((T.centerGrid i).2 : ℝ) - 2 < 2 * ((T.centerGrid k).2 : ℝ) + 1))
      ext <;> simp [sideStep_def] <;> omega
    · have hdy1 : 2 * (T.centerGrid k).2 - 1 < 2 * (T.centerGrid i).2 + 1 := by
        exact_mod_cast (by linarith [hp.2.2] :
          (2 * ((T.centerGrid k).2 : ℝ) - 1 < 2 * ((T.centerGrid i).2 : ℝ) + 1))
      have hdy2 : 2 * (T.centerGrid i).2 - 1 < 2 * (T.centerGrid k).2 + 1 := by
        exact_mod_cast (by linarith [hp.2.1] :
          (2 * ((T.centerGrid i).2 : ℝ) - 1 < 2 * ((T.centerGrid k).2 : ℝ) + 1))
      have hdx1 : 2 * (T.centerGrid i).1 + 1 < 2 * (T.centerGrid k).1 + 1 := by
        exact_mod_cast (by linarith [hp.1] :
          (2 * ((T.centerGrid i).1 : ℝ) + 1 < 2 * ((T.centerGrid k).1 : ℝ) + 1))
      have hdx2 : 2 * (T.centerGrid k).1 - 1 < 2 * (T.centerGrid i).1 + 2 := by
        exact_mod_cast (by linarith [hp.1] :
          (2 * ((T.centerGrid k).1 : ℝ) - 1 < 2 * ((T.centerGrid i).1 : ℝ) + 2))
      ext <;> simp [sideStep_def] <;> omega
    · have hdx1 : 2 * (T.centerGrid k).1 - 1 < 2 * (T.centerGrid i).1 + 1 := by
        exact_mod_cast (by linarith [hp.2.2] :
          (2 * ((T.centerGrid k).1 : ℝ) - 1 < 2 * ((T.centerGrid i).1 : ℝ) + 1))
      have hdx2 : 2 * (T.centerGrid i).1 - 1 < 2 * (T.centerGrid k).1 + 1 := by
        exact_mod_cast (by linarith [hp.2.1] :
          (2 * ((T.centerGrid i).1 : ℝ) - 1 < 2 * ((T.centerGrid k).1 : ℝ) + 1))
      have hdy1 : 2 * (T.centerGrid i).2 + 1 < 2 * (T.centerGrid k).2 + 1 := by
        exact_mod_cast (by linarith [hp.1] :
          (2 * ((T.centerGrid i).2 : ℝ) + 1 < 2 * ((T.centerGrid k).2 : ℝ) + 1))
      have hdy2 : 2 * (T.centerGrid k).2 - 1 < 2 * (T.centerGrid i).2 + 2 := by
        exact_mod_cast (by linarith [hp.1] :
          (2 * ((T.centerGrid k).2 : ℝ) - 1 < 2 * ((T.centerGrid i).2 : ℝ) + 2))
      ext <;> simp [sideStep_def] <;> omega
    · have hdy1 : 2 * (T.centerGrid k).2 - 1 < 2 * (T.centerGrid i).2 + 1 := by
        exact_mod_cast (by linarith [hp.2.2] :
          (2 * ((T.centerGrid k).2 : ℝ) - 1 < 2 * ((T.centerGrid i).2 : ℝ) + 1))
      have hdy2 : 2 * (T.centerGrid i).2 - 1 < 2 * (T.centerGrid k).2 + 1 := by
        exact_mod_cast (by linarith [hp.2.1] :
          (2 * ((T.centerGrid i).2 : ℝ) - 1 < 2 * ((T.centerGrid k).2 : ℝ) + 1))
      have hdx1 : 2 * (T.centerGrid k).1 - 1 < 2 * (T.centerGrid i).1 - 1 := by
        exact_mod_cast (by linarith [hp.1] :
          (2 * ((T.centerGrid k).1 : ℝ) - 1 < 2 * ((T.centerGrid i).1 : ℝ) - 1))
      have hdx2 : 2 * (T.centerGrid i).1 - 2 < 2 * (T.centerGrid k).1 + 1 := by
        exact_mod_cast (by linarith [hp.1] :
          (2 * ((T.centerGrid i).1 : ℝ) - 2 < 2 * ((T.centerGrid k).1 : ℝ) + 1))
      ext <;> simp [sideStep_def] <;> omega
  exact hmem_ext k hstep

/-- Closed-edge geometric exterior boundary theorem: for `(i, s) ∈ exteriorEdges T`, the full
edge segment `tileEdgeSeg T i s` lies in the topological frontier of `⋃ k, tileClosedRect T k`. -/
theorem tileEdgeSeg_subset_frontier_of_mem_exteriorEdges {N : ℕ} (T : SquareTiling N)
    {i : Fin N} {s : SquareSide} (he : (i, s) ∈ exteriorEdges T) :
    tileEdgeSeg T i s ⊆ frontier (⋃ k : Fin N, tileClosedRect T k) := by
  have hsub := tileEdgeInterior_subset_frontier_of_mem_exteriorEdges T he
  have hcl : tileEdgeSeg T i s ⊆ closure (tileEdgeInterior T i s) := by
    intro p hp
    rw [Metric.mem_closure_iff]
    intro ε hε
    let m : EuclideanSpace ℝ (Fin 2) :=
      point2D (2 * ((T.centerGrid i).1 : ℝ) + (sideStep s).1)
        (2 * ((T.centerGrid i).2 : ℝ) + (sideStep s).2)
    have hm_int : m ∈ tileEdgeInterior T i s := by
      cases s <;>
        simp only [tileEdgeInterior_def, m, sideStep_def, point2D_apply_zero,
          point2D_apply_one, Set.mem_ofPred_eq, Int.cast_zero, Int.cast_one, Int.cast_neg]
      · exact ⟨by linarith, by linarith, by linarith⟩
      · exact ⟨trivial, by linarith, by linarith⟩
      · exact ⟨trivial, by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith, by linarith⟩
    by_cases hdist : dist p m = 0
    · exact ⟨m, hm_int, by simpa [dist_eq_zero.mp hdist] using hε⟩
    · have hdpos : 0 < dist p m := lt_of_le_of_ne dist_nonneg (Ne.symm hdist)
      let t : ℝ := min (1 / 2) (ε / (2 * dist p m))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨(1 - t) • p + t • m, ?_, ?_⟩
      · cases s <;>
          simp only [tileEdgeSeg_def, tileEdgeInterior_def, m, sideStep_def, mem_interfaceSeg,
            Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            point2D_apply_zero, point2D_apply_one, Int.cast_zero, Int.cast_one,
            Int.cast_neg] at hp ⊢
        · refine ⟨by ring_nf; rw [hp.1]; ring, ?_, ?_⟩ <;> nlinarith [hp.2.1, hp.2.2]
        · refine ⟨by ring_nf; rw [hp.1]; ring, ?_, ?_⟩ <;> nlinarith [hp.2.1, hp.2.2]
        · refine ⟨by ring_nf; rw [hp.1]; ring, ?_, ?_⟩ <;> nlinarith [hp.2.1, hp.2.2]
        · refine ⟨by ring_nf; rw [hp.1]; ring, ?_, ?_⟩ <;> nlinarith [hp.2.1, hp.2.2]
      · have hdiff : p - ((1 - t) • p + t • m) = t • (p - m) := by
          ext j; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm]
        calc t * dist p m ≤ ε / (2 * dist p m) * dist p m :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hdpos.le
          _ = ε / 2 := by field_simp [hdpos.ne']
          _ < ε := half_lt_self hε
  exact hcl.trans ((closure_minimal hsub isClosed_frontier))

/-- Partition equation count: `|B| + |B^\complement| = 4 N` for every `N`-tile square tiling. -/
theorem card_exteriorEdges_add_interfaceEdges {N : ℕ} (T : SquareTiling N) :
    (exteriorEdges T).card + (interfaceEdges T).card = 4 * N := by
  rw [interfaceEdges, Finset.card_add_card_compl]
  simp [Fintype.card_prod, SquareSide.card_squareSide, mul_comm]

/-- Constructive partner index in `interfaceEdges T` for any `(i, s) ∈ interfaceEdges T`. -/
noncomputable def interfacePartner {N : ℕ} (T : SquareTiling N) (e : ↥(interfaceEdges T)) :
    ↥(interfaceEdges T) := by
  classical
  let j : Fin N := Classical.choose ((mem_interfaceEdges T e.1).mp e.2)
  have hj : T.centerGrid j = T.centerGrid e.1.1 + sideStep e.1.2 :=
    Classical.choose_spec ((mem_interfaceEdges T e.1).mp e.2)
  have hmem : (j, e.1.2.opposite) ∈ interfaceEdges T := by
    refine (mem_interfaceEdges T (j, e.1.2.opposite)).mpr ⟨e.1.1, ?_⟩
    rw [hj, sideStep_opposite, add_neg_cancel_right]
  exact ⟨(j, e.1.2.opposite), hmem⟩

private lemma interfacePartner_fst_spec {N : ℕ} (T : SquareTiling N) (e : ↥(interfaceEdges T)) :
    T.centerGrid (interfacePartner T e).1.1 = T.centerGrid e.1.1 + sideStep e.1.2 := by
  classical
  exact Classical.choose_spec ((mem_interfaceEdges T e.1).mp e.2)

private lemma interfacePartner_snd {N : ℕ} (T : SquareTiling N) (e : ↥(interfaceEdges T)) :
    (interfacePartner T e).1.2 = e.1.2.opposite := rfl

/-- `interfacePartner` is an involution on `↥(interfaceEdges T)`. -/
theorem interfacePartner_involutive {N : ℕ} (T : SquareTiling N) :
    Function.Involutive (interfacePartner T) := by
  intro e
  apply Subtype.ext
  apply Prod.ext
  · apply T.centerGrid.injective
    calc T.centerGrid (interfacePartner T (interfacePartner T e)).1.1
        = T.centerGrid (interfacePartner T e).1.1 + sideStep (interfacePartner T e).1.2 :=
            interfacePartner_fst_spec T (interfacePartner T e)
      _ = (T.centerGrid e.1.1 + sideStep e.1.2) + sideStep e.1.2.opposite := by
            rw [interfacePartner_fst_spec T e, interfacePartner_snd T e]
      _ = T.centerGrid e.1.1 := by
            rw [sideStep_opposite, add_neg_cancel_right]
  · simp [interfacePartner_snd]

/-- `interfacePartner` has no fixed points on `↥(interfaceEdges T)`. -/
theorem interfacePartner_ne {N : ℕ} (T : SquareTiling N) (e : ↥(interfaceEdges T)) :
    interfacePartner T e ≠ e := by
  intro h
  have h2 := congrArg (fun x : ↥(interfaceEdges T) ↦ x.1.2) h
  exact e.1.2.opposite_ne (by simpa [interfacePartner_snd] using h2)

/-- Fixed-point-free involutive equivalence pairing opposite sides of each interface edge. -/
noncomputable def interfacePartnerEquiv {N : ℕ} (T : SquareTiling N) :
    ↥(interfaceEdges T) ≃ ↥(interfaceEdges T) :=
  (interfacePartner_involutive T).toPerm

/-- `interfacePartnerEquiv` is involutive. -/
@[simp, grind =]
theorem interfacePartnerEquiv_involutive {N : ℕ} (T : SquareTiling N) :
    Function.Involutive (interfacePartnerEquiv T) :=
  interfacePartner_involutive T

/-- `interfacePartnerEquiv` is fixed-point-free. -/
theorem interfacePartnerEquiv_ne {N : ℕ} (T : SquareTiling N) (e : ↥(interfaceEdges T)) :
    interfacePartnerEquiv T e ≠ e :=
  interfacePartner_ne T e

/-- Opposite outward normals cancel across `interfacePartnerEquiv`: `n₁ + n₂ = 0`. -/
theorem sideNormal_add_interfacePartnerEquiv {N : ℕ} (T : SquareTiling N)
    (e : ↥(interfaceEdges T)) :
    sideNormal e.1.2 + sideNormal (interfacePartnerEquiv T e).1.2 = 0 := by
  change sideNormal e.1.2 + sideNormal (interfacePartner T e).1.2 = 0
  rw [interfacePartner_snd, sideNormal_opposite, add_neg_cancel]

/-- Geometric edge segments coincide across `interfacePartnerEquiv`. -/
theorem tileEdgeSeg_interfacePartnerEquiv {N : ℕ} (T : SquareTiling N)
    (e : ↥(interfaceEdges T)) :
    tileEdgeSeg T e.1.1 e.1.2 =
      tileEdgeSeg T (interfacePartnerEquiv T e).1.1 (interfacePartnerEquiv T e).1.2 := by
  change tileEdgeSeg T e.1.1 e.1.2 =
    tileEdgeSeg T (interfacePartner T e).1.1 (interfacePartner T e).1.2
  rw [interfacePartner_snd]
  exact tileEdgeSeg_eq_of_neighbor T (interfacePartner_fst_spec T e)

private lemma even_card_of_involutive_ne {α : Type*} [Fintype α]
    (f : α → α) (hf_inv : Function.Involutive f) (hf_ne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  suffices h : ∀ (s : Finset α), (∀ x ∈ s, f x ∈ s) → Even s.card by
    simpa [Finset.card_univ] using h Finset.univ (fun _ _ ↦ Finset.mem_univ _)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hfx : f x ∈ s := hs x hx
      have hne_fx : f x ≠ x := hf_ne x
      let s' := (s.erase x).erase (f x)
      have hs'_sub : s' ⊂ s := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
          fun heq ↦ by have : x ∈ s' := heq ▸ hx; simp [s'] at this⟩
      have hs'_closed : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        simp only [s', Finset.mem_erase] at hy ⊢
        refine ⟨?_, ?_, hs y hy.2.2⟩
        · intro hfy
          have hff := congrArg f hfy
          rw [hf_inv y, hf_inv x] at hff
          exact hy.2.1 hff
        · intro hfy
          have hff := congrArg f hfy
          rw [hf_inv y] at hff
          exact hy.1 hff
      have hev' := ih s' hs'_sub hs'_closed
      have hcard : s.card = s'.card + 2 := by
        have hx' : x ∈ s.erase (f x) := Finset.mem_erase.mpr ⟨hne_fx.symm, hx⟩
        have h1 : (s.erase (f x)).card + 1 = s.card := Finset.card_erase_add_one hfx
        have h2 : ((s.erase (f x)).erase x).card + 1 = (s.erase (f x)).card :=
          Finset.card_erase_add_one hx'
        have heq_set : s' = (s.erase (f x)).erase x := by
          ext z; simp only [s', Finset.mem_erase]; tauto
        rw [heq_set]; omega
      rw [hcard]
      exact hev'.add ⟨1, rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact ⟨0, rfl⟩

/-- Because `interfacePartnerEquiv T` is a fixed-point-free involution, `(interfaceEdges T).card`
is always even for every square tiling `T`. -/
theorem even_card_interfaceEdges {N : ℕ} (T : SquareTiling N) :
    Even (interfaceEdges T).card := by
  classical
  have h := even_card_of_involutive_ne (interfacePartnerEquiv T)
    (interfacePartnerEquiv_involutive T) (interfacePartnerEquiv_ne T)
  simpa only [Fintype.card_coe] using h

/-- Total boundary + interface scalar equation count invariance: for EVERY square tiling `T` and
truncation parameter `Mstar`, assigning `Mstar` equations per exterior edge and `2 * Mstar`
equations per unordered interface edge yields identically `4 * N * Mstar` equations. -/
theorem boundary_plus_interface_eq_count {N : ℕ} (T : SquareTiling N) (Mstar : ℕ) :
    (exteriorEdges T).card * Mstar + ((interfaceEdges T).card / 2) * (2 * Mstar) =
      4 * N * Mstar := by
  obtain ⟨k, hk⟩ := (even_card_interfaceEdges T).exists_two_nsmul
  rw [nsmul_eq_mul] at hk
  have hdiv : (interfaceEdges T).card / 2 = k := by omega
  have hpart := card_exteriorEdges_add_interfaceEdges T
  rw [hdiv]
  calc (exteriorEdges T).card * Mstar + k * (2 * Mstar)
      = ((exteriorEdges T).card + 2 * k) * Mstar := by ring
    _ = ((exteriorEdges T).card + (interfaceEdges T).card) * Mstar := by
          congr 1; congr 1; exact hk.symm
    _ = 4 * N * Mstar := by rw [hpart]

/-- Grid vertex `(2 v.1 + 1, 2 v.2 + 1)` is an interior cross-point of `T` when all four
incident congruent tiles `(v.1, v.2)`, `(v.1 + 1, v.2)`, `(v.1, v.2 + 1)`, and
`(v.1 + 1, v.2 + 1)` belong to `T`. -/
def isCrossPoint {N : ℕ} (T : SquareTiling N) (v : ℤ × ℤ) : Prop :=
  v ∈ Set.range T.centerGrid ∧
    (v.1 + 1, v.2) ∈ Set.range T.centerGrid ∧
    (v.1, v.2 + 1) ∈ Set.range T.centerGrid ∧
    (v.1 + 1, v.2 + 1) ∈ Set.range T.centerGrid

/-- Definitional unfolding of `isCrossPoint`. -/
theorem isCrossPoint_def {N : ℕ} (T : SquareTiling N) (v : ℤ × ℤ) :
    isCrossPoint T v ↔
      v ∈ Set.range T.centerGrid ∧
      (v.1 + 1, v.2) ∈ Set.range T.centerGrid ∧
      (v.1, v.2 + 1) ∈ Set.range T.centerGrid ∧
      (v.1 + 1, v.2 + 1) ∈ Set.range T.centerGrid := Iff.rfl

/-- Decidability of `isCrossPoint T`. -/
scoped instance {N : ℕ} (T : SquareTiling N) : DecidablePred (isCrossPoint T) := fun v ↦
  inferInstanceAs (Decidable ((∃ i, T.centerGrid i = v) ∧
    (∃ i, T.centerGrid i = (v.1 + 1, v.2)) ∧
    (∃ i, T.centerGrid i = (v.1, v.2 + 1)) ∧
    (∃ i, T.centerGrid i = (v.1 + 1, v.2 + 1))))

/-- Physical intersection point `point2D (2 * v.1 + 1) (2 * v.2 + 1)` of an interior
cross-point belongs to the closures of all four incident tiles. -/
theorem crossPoint_mem_all_four_closures {N : ℕ} (T : SquareTiling N) {v : ℤ × ℤ}
    (hv : isCrossPoint T v) :
    ∃ i₀₀ i₁₀ i₀₁ i₁₁ : Fin N,
      i₀₀ ≠ i₁₀ ∧ i₀₀ ≠ i₀₁ ∧ i₀₀ ≠ i₁₁ ∧ i₁₀ ≠ i₀₁ ∧ i₁₀ ≠ i₁₁ ∧ i₀₁ ≠ i₁₁ ∧
      point2D (2 * (v.1 : ℝ) + 1) (2 * (v.2 : ℝ) + 1) ∈
        tileClosedRect T i₀₀ ∩ tileClosedRect T i₁₀ ∩
        tileClosedRect T i₀₁ ∩ tileClosedRect T i₁₁ := by
  obtain ⟨⟨i₀₀, h₀₀⟩, ⟨i₁₀, h₁₀⟩, ⟨i₀₁, h₀₁⟩, ⟨i₁₁, h₁₁⟩⟩ := hv
  refine ⟨i₀₀, i₁₀, i₀₁, i₁₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h, h₁₀] at h₀₀
    have := congrArg Prod.fst h₀₀; omega
  · intro h; rw [h, h₀₁] at h₀₀
    have := congrArg Prod.snd h₀₀; omega
  · intro h; rw [h, h₁₁] at h₀₀
    have := congrArg Prod.fst h₀₀; omega
  · intro h; rw [h, h₀₁] at h₁₀
    have := congrArg Prod.fst h₁₀; omega
  · intro h; rw [h, h₁₁] at h₁₀
    have := congrArg Prod.snd h₁₀; omega
  · intro h; rw [h, h₁₁] at h₀₁
    have := congrArg Prod.fst h₀₁; omega
  · have hx₀₀ : ((T.centerGrid i₀₀).1 : ℝ) = (v.1 : ℝ) := by exact_mod_cast congrArg Prod.fst h₀₀
    have hy₀₀ : ((T.centerGrid i₀₀).2 : ℝ) = (v.2 : ℝ) := by exact_mod_cast congrArg Prod.snd h₀₀
    have hx₁₀ : ((T.centerGrid i₁₀).1 : ℝ) = (v.1 : ℝ) + 1 := by
      exact_mod_cast congrArg Prod.fst h₁₀
    have hy₁₀ : ((T.centerGrid i₁₀).2 : ℝ) = (v.2 : ℝ) := by exact_mod_cast congrArg Prod.snd h₁₀
    have hx₀₁ : ((T.centerGrid i₀₁).1 : ℝ) = (v.1 : ℝ) := by exact_mod_cast congrArg Prod.fst h₀₁
    have hy₀₁ : ((T.centerGrid i₀₁).2 : ℝ) = (v.2 : ℝ) + 1 := by
      exact_mod_cast congrArg Prod.snd h₀₁
    have hx₁₁ : ((T.centerGrid i₁₁).1 : ℝ) = (v.1 : ℝ) + 1 := by
      exact_mod_cast congrArg Prod.fst h₁₁
    have hy₁₁ : ((T.centerGrid i₁₁).2 : ℝ) = (v.2 : ℝ) + 1 := by
      exact_mod_cast congrArg Prod.snd h₁₁
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp [hx₀₀, hy₀₀]; constructor <;> linarith
    · simp [hx₁₀, hy₁₀]; constructor <;> linarith
    · simp [hx₀₁, hy₀₁]; constructor <;> linarith
    · simp [hx₁₁, hy₁₁]; constructor <;> linarith

/-! #### Canonical Benchmark Tilings from the Paper -/

/-- Canonical two-subdomain decomposition (`Ω₁` at `(0, 0)`, `Ω₂` at `(1, 0)`). -/
def twoSquareTiling : SquareTiling 2 where
  centerGrid := ⟨fun i ↦ match i with | 0 => (0, 0) | 1 => (1, 0),
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The two-square tiling has `6` exterior edges (`|B| = 6`) and `2` interface edges
(`|B^\complement| = 2`). -/
theorem twoSquareTiling_edge_cards :
    (exteriorEdges twoSquareTiling).card = 6 ∧
      (interfaceEdges twoSquareTiling).card = 2 := by
  decide

/-- The two-square interface consists precisely of `((0, right))` and `((1, left))`, sharing the
vertical segment `x = 1, y ∈ [-1, 1]`. -/
theorem twoSquareTiling_interface_edges :
    interfaceEdges twoSquareTiling = {(0, .right), (1, .left)} ∧
      tileEdgeSeg twoSquareTiling 0 .right = interfaceSeg 1 (-1) 1 ∧
      tileEdgeSeg twoSquareTiling 1 .left = interfaceSeg 1 (-1) 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · ext p
    have hc0 : twoSquareTiling.centerGrid 0 = (0, 0) := rfl
    simp [tileEdgeSeg_def, hc0]
  · ext p
    have hc1 : twoSquareTiling.centerGrid 1 = (1, 0) := rfl
    simp [tileEdgeSeg_def, hc1]
    norm_num

/-- Horizontal duct tiling of `N` congruent squares `((0, 0), (1, 0), ..., (N - 1, 0))`. -/
def ductTiling (N : ℕ) : SquareTiling N where
  centerGrid := ⟨fun i ↦ ((i : ℤ), 0), fun i j h ↦ by
    have hi := congrArg Prod.fst h
    exact Fin.ext (Int.ofNat.inj hi)⟩

/-- Every horizontal duct tiling has zero interior cross-points. -/
theorem ductTiling_no_crossPoints (N : ℕ) (v : ℤ × ℤ) : ¬ isCrossPoint (ductTiling N) v := by
  rintro ⟨⟨i, hi⟩, _, ⟨j, hj⟩, _⟩
  have h1 := congrArg Prod.snd hi
  have h2 := congrArg Prod.snd hj
  change (0 : ℤ) = v.2 at h1
  change (0 : ℤ) = v.2 + 1 at h2
  omega

/-- Exterior and interface edge counts of a horizontal duct tiling of length `N ≥ 1`:
`|B| = 2 N + 2` and `|B^\complement| = 2 N - 2`. -/
theorem ductTiling_edge_cards {N : ℕ} (hN : 1 ≤ N) :
    (exteriorEdges (ductTiling N)).card = 2 * N + 2 ∧
      (interfaceEdges (ductTiling N)).card = 2 * (N - 1) := by
  suffices h : (interfaceEdges (ductTiling N)).card = 2 * (N - 1) by
    have hsum := card_exteriorEdges_add_interfaceEdges (ductTiling N)
    exact ⟨by omega, h⟩
  have heq : interfaceEdges (ductTiling N) =
      (Finset.univ.filter fun e : Fin N × SquareSide ↦
        (e.2 = .right ∧ (e.1 : ℕ) + 1 < N) ∨ (e.2 = .left ∧ 0 < (e.1 : ℕ))) := by
    ext ⟨i, s⟩
    simp only [mem_interfaceEdges, Finset.mem_filter, Finset.mem_univ, true_and, ductTiling]
    constructor
    · rintro ⟨j, hj⟩
      have hfst : ((j : ℕ) : ℤ) = ((i : ℕ) : ℤ) + (sideStep s).1 := congrArg Prod.fst hj
      have hsnd : (0 : ℤ) = (0 : ℤ) + (sideStep s).2 := congrArg Prod.snd hj
      cases s <;> simp [sideStep_def] at hfst hsnd
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
    · rintro (⟨rfl, hlt⟩ | ⟨rfl, hpos⟩)
      · refine ⟨⟨(i : ℕ) + 1, hlt⟩, Prod.ext ?_ ?_⟩
        · change (((i : ℕ) + 1 : ℕ) : ℤ) = ((i : ℕ) : ℤ) + 1; omega
        · rfl
      · refine ⟨⟨(i : ℕ) - 1, by omega⟩, Prod.ext ?_ ?_⟩
        · change (((i : ℕ) - 1 : ℕ) : ℤ) = ((i : ℕ) : ℤ) + -1; omega
        · rfl
  rw [heq]
  have hsplit : (Finset.univ.filter fun e : Fin N × SquareSide ↦
        (e.2 = .right ∧ (e.1 : ℕ) + 1 < N) ∨ (e.2 = .left ∧ 0 < (e.1 : ℕ))) =
      ((Finset.univ.filter fun i : Fin N ↦ (i : ℕ) + 1 < N).map
        ⟨fun i ↦ (i, .right), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩) ∪
      ((Finset.univ.filter fun i : Fin N ↦ 0 < (i : ℕ)).map
        ⟨fun i ↦ (i, .left), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩) := by
    ext ⟨i, s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      Prod.ext_iff]
    constructor
    · rintro (⟨rfl, h1⟩ | ⟨rfl, h2⟩)
      · left; exact ⟨i, h1, rfl, rfl⟩
      · right; exact ⟨i, h2, rfl, rfl⟩
    · rintro (⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, ha⟩
      · exact Or.inr ⟨rfl, ha⟩
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  · have hr : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) + 1 < N).card = N - 1 := by
      have : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) + 1 < N) =
          (Finset.univ.erase ⟨N - 1, by omega⟩) := by
        ext i; simp [Fin.ext_iff]; omega
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hl : (Finset.univ.filter fun i : Fin N ↦ 0 < (i : ℕ)).card = N - 1 := by
      have : (Finset.univ.filter fun i : Fin N ↦ 0 < (i : ℕ)) =
          (Finset.univ.erase ⟨0, hN⟩) := by
        ext i; simp [Fin.ext_iff]; omega
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [hr, hl]; omega
  · rw [Finset.disjoint_left]
    rintro ⟨i, s⟩ h1 h2
    simp only [Finset.mem_map, Prod.ext_iff] at h1 h2
    obtain ⟨_, _, _, hsr⟩ := h1
    obtain ⟨_, _, _, hsl⟩ := h2
    rw [← hsr] at hsl
    cases hsl

/-- `Nd × Nd` square-grid tiling of `N = Nd * Nd` squares with bottom-left corner at `(0, 0)`. -/
def squareGridTiling (Nd : ℕ) : SquareTiling (Nd * Nd) where
  centerGrid :=
    { toFun := fun i ↦ (((i : ℕ) % Nd : ℤ), ((i : ℕ) / Nd : ℤ))
      inj' := fun i j h ↦ by
        have h1 : (i : ℕ) % Nd = (j : ℕ) % Nd := Int.ofNat.inj (congrArg Prod.fst h)
        have h2 : (i : ℕ) / Nd = (j : ℕ) / Nd := Int.ofNat.inj (congrArg Prod.snd h)
        exact Fin.ext (by
          rw [← Nat.div_add_mod i Nd, ← Nat.div_add_mod j Nd, h1, h2]) }

/-- Center grid coordinates of tile `i` in `squareGridTiling Nd`. -/
@[simp, grind =]
theorem squareGridTiling_centerGrid_apply (Nd : ℕ) (i : Fin (Nd * Nd)) :
    (squareGridTiling Nd).centerGrid i = (((i : ℕ) % Nd : ℤ), ((i : ℕ) / Nd : ℤ)) := rfl

/-- Cross-point characterization for `squareGridTiling Nd`: `v` is an interior cross-point if and
only if `0 ≤ v.1`, `v.1 + 1 < Nd`, `0 ≤ v.2`, and `v.2 + 1 < Nd`, giving `(Nd - 1)^2`
interior cross-points for `Nd ≥ 2`. -/
theorem squareGridTiling_isCrossPoint_iff {Nd : ℕ} (hNd : 2 ≤ Nd) (v : ℤ × ℤ) :
    isCrossPoint (squareGridTiling Nd) v ↔
      0 ≤ v.1 ∧ v.1 + 1 < Nd ∧ 0 ≤ v.2 ∧ v.2 + 1 < Nd := by
  have hrange : ∀ w : ℤ × ℤ, w ∈ Set.range (squareGridTiling Nd).centerGrid ↔
      0 ≤ w.1 ∧ w.1 < Nd ∧ 0 ≤ w.2 ∧ w.2 < Nd := by
    intro w
    constructor
    · rintro ⟨i, hi⟩
      have hi1 : w.1 = (((i : ℕ) % Nd : ℕ) : ℤ) := congrArg Prod.fst hi.symm
      have hi2 : w.2 = (((i : ℕ) / Nd : ℕ) : ℤ) := congrArg Prod.snd hi.symm
      rw [hi1, hi2]
      refine ⟨Int.natCast_nonneg _, ?_, Int.natCast_nonneg _, ?_⟩
      · exact_mod_cast Nat.mod_lt (i : ℕ) (by omega)
      · exact_mod_cast (Nat.div_lt_iff_lt_mul (by omega : 0 < Nd)).mpr i.isLt
    · rintro ⟨hx0, hx1, hy0, hy1⟩
      obtain ⟨a, ha_eq⟩ := Int.eq_ofNat_of_zero_le hx0
      obtain ⟨b, hb_eq⟩ := Int.eq_ofNat_of_zero_le hy0
      have ha : a < Nd := by omega
      have hb : b < Nd := by omega
      have hidx : b * Nd + a < Nd * Nd := by nlinarith
      refine ⟨⟨b * Nd + a, hidx⟩, Prod.ext ?_ ?_⟩
      · change (((b * Nd + a : ℕ) % Nd : ℕ) : ℤ) = w.1
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, ← ha_eq]
      · change (((b * Nd + a : ℕ) / Nd : ℕ) : ℤ) = w.2
        rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < Nd), Nat.div_eq_of_lt ha,
          zero_add, ← hb_eq]
  rw [isCrossPoint_def, hrange, hrange, hrange, hrange]
  omega

/-- Exact count of interior cross-points in `squareGridTiling Nd` (`Nd ≥ 2`) is `(Nd - 1)^2`. -/
theorem squareGridTiling_crossPoint_card {Nd : ℕ} (hNd : 2 ≤ Nd) :
    (Finset.product (Finset.Ico (0 : ℤ) (Nd - 1)) (Finset.Ico (0 : ℤ) (Nd - 1))).card =
      (Nd - 1) ^ 2 ∧
    ∀ v : ℤ × ℤ, v ∈ Finset.product (Finset.Ico (0 : ℤ) (Nd - 1)) (Finset.Ico (0 : ℤ) (Nd - 1)) ↔
      isCrossPoint (squareGridTiling Nd) v := by
  refine ⟨?_, ?_⟩
  · simp [Finset.card_product, Int.card_Ico]; ring
  · intro v
    erw [Finset.mem_product]
    rw [Finset.mem_Ico, Finset.mem_Ico, squareGridTiling_isCrossPoint_iff hNd]
    omega

/-- In the `3 × 3` square decomposition (`squareGridTiling 3`), the center tile at index `4`
(grid position `(1, 1)`) is strictly interior: all four of its sides lie in `interfaceEdges`
(zero boundary conditions), and all four of its corners are interior cross-points. -/
theorem squareGridTiling_three_center_interior :
    (∀ s : SquareSide, (⟨4, by norm_num⟩, s) ∈ interfaceEdges (squareGridTiling 3)) ∧
      (isCrossPoint (squareGridTiling 3) (0, 0) ∧
       isCrossPoint (squareGridTiling 3) (1, 0) ∧
       isCrossPoint (squareGridTiling 3) (0, 1) ∧
       isCrossPoint (squareGridTiling 3) (1, 1)) := by
  refine ⟨fun s ↦ ?_, ?_⟩
  · cases s <;> decide
  · simp only [squareGridTiling_isCrossPoint_iff (by norm_num : 2 ≤ 3)]
    omega

/-- Three-subdomain "Block L" decomposition (`Ω₁` at `(0, 0)`, `Ω₂` at `(1, 0)`, `Ω₃` at `(0, -1)`)
with interfaces at `x = 1` and `y = -1` and a reentrant corner at `(1, -1)`. -/
def blockLTiling : SquareTiling 3 where
  centerGrid := ⟨fun i ↦ match i with
      | 0 => (0, 0)
      | 1 => (1, 0)
      | 2 => (0, -1),
    fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Exterior and interface properties of `blockLTiling`: `|B| = 8`, `|B^\complement| = 4`, the
interfaces lie on `x = 1` and `y = -1`, and `(1, -1)` lies on the intersection of `x = 1` and
`y = -1` (reentrant corner). -/
theorem blockLTiling_properties :
    (exteriorEdges blockLTiling).card = 8 ∧
      (interfaceEdges blockLTiling).card = 4 ∧
      interfaceEdges blockLTiling =
        {(0, .right), (1, .left), (0, .bottom), (2, .top)} ∧
      tileEdgeSeg blockLTiling 0 .right = interfaceSeg 1 (-1) 1 ∧
      point2D 1 (-1) ∈ tileEdgeSeg blockLTiling 0 .right ∩ tileEdgeSeg blockLTiling 0 .bottom := by
  have hc0 : blockLTiling.centerGrid 0 = (0, 0) := rfl
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · ext p; simp [tileEdgeSeg_def, hc0]
  · simp [tileEdgeSeg_def, hc0, mem_interfaceSeg, Set.mem_ofPred_eq]

/-! ### Part 2: Economy QR Factorization and Unique Euclidean Least-Squares Solver -/

/-- Economy ("thin") QR factorization predicate for a complex matrix `A : Matrix m p ℂ`:
`A = Q * R` with `Q : Matrix m p ℂ` having orthonormal columns (`Qᴴ * Q = 1`) and
`R : Matrix p p ℂ` invertible and upper triangular. -/
def IsEconomyQR {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p] [LinearOrder p]
    (A : Matrix m p ℂ) (Q : Matrix m p ℂ) (R : Matrix p p ℂ) : Prop :=
  A = Q * R ∧ Qᴴ * Q = 1 ∧ R.IsUpperTriangular ∧ IsUnit R

/-- Definitional unfolding of `IsEconomyQR`. -/
theorem isEconomyQR_def {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p] [LinearOrder p]
    (A : Matrix m p ℂ) (Q : Matrix m p ℂ) (R : Matrix p p ℂ) :
    IsEconomyQR A Q R ↔ A = Q * R ∧ Qᴴ * Q = 1 ∧ R.IsUpperTriangular ∧ IsUnit R :=
  Iff.rfl

/-- **Existence of economy QR factorization** for any finite complex matrix `A : Matrix m p ℂ`
with full column rank (`Function.Injective A.mulVec`). -/
theorem exists_isEconomyQR {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p] [LinearOrder p]
    {A : Matrix m p ℂ} (hA : Function.Injective A.mulVec) :
    ∃ (Q : Matrix m p ℂ) (R : Matrix p p ℂ), IsEconomyQR A Q R := by
  have hGram : (Aᴴ * A).PosDef := Matrix.PosDef.conjTranspose_mul_self A hA
  obtain ⟨P, hP_tri, hP_eq⟩ := hGram.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one
  have hP_eq' : Pᴴ * (Aᴴ * A) * P = (1 : Matrix p p ℂ) := by
    ext i j
    have hij := congrFun (congrFun hP_eq i) j
    rcases eq_or_ne i j with rfl | hne
    · simpa [Matrix.one_apply] using hij
    · simpa [Matrix.one_apply, hne] using hij
  have hP_unit : IsUnit P := by
    have hdet : P.det ≠ 0 := by
      intro h0
      have hdet_eq : (Pᴴ * (Aᴴ * A) * P).det = (1 : Matrix p p ℂ).det := congrArg Matrix.det hP_eq'
      rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hdet_eq
      exact zero_ne_one hdet_eq
    exact (Matrix.isUnit_iff_isUnit_det P).mpr (Ne.isUnit hdet)
  let _ : Invertible P := hP_unit.invertible
  let Q : Matrix m p ℂ := A * P
  let R : Matrix p p ℂ := P⁻¹
  refine ⟨Q, R, ?_, ?_, ?_, ?_⟩
  · change A = (A * P) * P⁻¹
    rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  · calc Qᴴ * Q = (Pᴴ * Aᴴ) * (A * P) := by simp [Q, Matrix.conjTranspose_mul]
      _ = Pᴴ * (Aᴴ * A) * P := by simp only [Matrix.mul_assoc]
      _ = 1 := hP_eq'
  · exact Matrix.blockTriangular_inv_of_blockTriangular hP_tri
  · exact (Matrix.isUnit_nonsing_inv_iff).mpr hP_unit

/-- Economy QR backsolve formula `c = R⁻¹ Qᴴ F`. -/
noncomputable def qrLeastSquaresSolve {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (Q : Matrix m p ℂ) (R : Matrix p p ℂ) (F : m → ℂ) : p → ℂ :=
  R⁻¹ *ᵥ (Qᴴ *ᵥ F)

/-- Definitional unfolding of `qrLeastSquaresSolve`. -/
theorem qrLeastSquaresSolve_def {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (Q : Matrix m p ℂ) (R : Matrix p p ℂ) (F : m → ℂ) :
    qrLeastSquaresSolve Q R F = R⁻¹ *ᵥ (Qᴴ *ᵥ F) := rfl

private lemma normal_eq_of_isEconomyQR {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    [LinearOrder p] {A : Matrix m p ℂ} {Q : Matrix m p ℂ} {R : Matrix p p ℂ}
    (hQR : IsEconomyQR A Q R) (F : m → ℂ) :
    (Aᴴ * A) *ᵥ qrLeastSquaresSolve Q R F = Aᴴ *ᵥ F := by
  rcases hQR with ⟨hA, hQ, _, hR⟩
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  calc (Aᴴ * A) *ᵥ (R⁻¹ *ᵥ (Qᴴ *ᵥ F))
      = ((Rᴴ * (Qᴴ * Q) * R) * R⁻¹) *ᵥ (Qᴴ *ᵥ F) := by
          rw [hA, Matrix.conjTranspose_mul, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_assoc]
    _ = (Rᴴ * R * R⁻¹) *ᵥ (Qᴴ *ᵥ F) := by rw [hQ, Matrix.mul_one]
    _ = (Rᴴ * (R * R⁻¹)) *ᵥ (Qᴴ *ᵥ F) := by simp only [Matrix.mul_assoc]
    _ = Rᴴ *ᵥ (Qᴴ *ᵥ F) := by rw [Matrix.mul_nonsing_inv R hdet, Matrix.mul_one]
    _ = Aᴴ *ᵥ F := by rw [hA, Matrix.conjTranspose_mul, Matrix.mulVec_mulVec]

/-- Any `IsEconomyQR` factor satisfies `Function.Injective A.mulVec`. -/
theorem IsEconomyQR.mulVec_injective {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    [LinearOrder p] {A : Matrix m p ℂ} {Q : Matrix m p ℂ} {R : Matrix p p ℂ}
    (hQR : IsEconomyQR A Q R) :
    Function.Injective A.mulVec := by
  rcases hQR with ⟨hA, hQ, _, hR⟩
  have hQ_inj : Function.Injective Q.mulVec := by
    intro x y hxy
    have h1 := congrArg (Qᴴ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hQ] using h1
  have hR_inj : Function.Injective R.mulVec := Matrix.mulVec_injective_of_isUnit hR
  intro x y hxy
  rw [hA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
  exact hR_inj (hQ_inj hxy)

/-- **Euclidean least-squares optimality of `qrLeastSquaresSolve`**: whenever `IsEconomyQR A Q R`,
the vector `c = R⁻¹ Qᴴ b` solves `Matrix.IsLeastSquaresSol A b c`. -/
theorem isLeastSquaresSol_qrLeastSquaresSolve {m p : Type*} [Fintype m]
    [Fintype p] [DecidableEq p] [LinearOrder p]
    {A : Matrix m p ℂ} {Q : Matrix m p ℂ} {R : Matrix p p ℂ}
    (hQR : IsEconomyQR A Q R) (b : EuclideanSpace ℂ m) :
    Matrix.IsLeastSquaresSol A b (WithLp.toLp 2 (qrLeastSquaresSolve Q R b.ofLp)) := by
  classical
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  exact normal_eq_of_isEconomyQR hQR b.ofLp

/-- **Uniqueness of the QR least-squares minimizer**: for `IsEconomyQR A Q R`, a vector
`y : EuclideanSpace ℂ p` is a least-squares solution to `(A, b)` if and only if
`y = WithLp.toLp 2 (qrLeastSquaresSolve Q R b.ofLp)`. -/
theorem isLeastSquaresSol_iff_eq_qrLeastSquaresSolve {m p : Type*} [Fintype m]
    [Fintype p] [DecidableEq p] [LinearOrder p]
    {A : Matrix m p ℂ} {Q : Matrix m p ℂ} {R : Matrix p p ℂ}
    (hQR : IsEconomyQR A Q R) (b : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ p) :
    Matrix.IsLeastSquaresSol A b y ↔
      y = WithLp.toLp 2 (qrLeastSquaresSolve Q R b.ofLp) := by
  classical
  constructor
  · intro hy
    have hny := (Matrix.isLeastSquaresSol_iff_normal_mulVec.mp hy)
    have hnc := normal_eq_of_isEconomyQR hQR b.ofLp
    have hgram : (Aᴴ * A).PosDef := Matrix.PosDef.conjTranspose_mul_self A hQR.mulVec_injective
    have heq : y.ofLp = qrLeastSquaresSolve Q R b.ofLp :=
      hgram.mulVec_injective (hny.trans hnc.symm)
    exact (WithLp.ofLp_injective 2) heq
  · rintro rfl
    exact isLeastSquaresSol_qrLeastSquaresSolve hQR b

/-- **Exact consistency recovery**: when `A *ᵥ x = F` holds exactly, the economy QR least-squares
formula recovers `x` with zero residual. -/
theorem qrLeastSquaresSolve_eq_of_mulVec_eq {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    [LinearOrder p] {A : Matrix m p ℂ} {Q : Matrix m p ℂ} {R : Matrix p p ℂ}
    (hQR : IsEconomyQR A Q R) {x : p → ℂ} {F : m → ℂ} (hx : A *ᵥ x = F) :
    qrLeastSquaresSolve Q R F = x := by
  have hgram : (Aᴴ * A).PosDef := Matrix.PosDef.conjTranspose_mul_self A hQR.mulVec_injective
  refine hgram.mulVec_injective ?_
  rw [normal_eq_of_isEconomyQR hQR F, ← hx, Matrix.mulVec_mulVec]

/-! ### Part 3: Algorithmic Operation Counts and Asymptotic Complexity Bounds -/

/-- Asymptotic operation count `(n : ℝ) ^ 2 * Real.log (n : ℝ)` for a single discrete auxiliary
problem solve `G^{(h)}` on an `n × n` Cartesian grid via sine-FFT and tridiagonal solves. -/
noncomputable def auxSolveCost (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * Real.log (n : ℝ)

/-- Definitional unfolding of `auxSolveCost`. -/
theorem auxSolveCost_def (n : ℕ) : auxSolveCost n = (n : ℝ) ^ 2 * Real.log (n : ℝ) := rfl

/-- Operation count `8 * M^* * auxSolveCost n` to construct one subdomain matrix `Q^{(i,*,*)}`. -/
noncomputable def singleQBuildCost (Mstar n : ℕ) : ℝ :=
  8 * (Mstar : ℝ) * auxSolveCost n

/-- Definitional unfolding of `singleQBuildCost`. -/
theorem singleQBuildCost_def (Mstar n : ℕ) :
    singleQBuildCost Mstar n = 8 * (Mstar : ℝ) * auxSolveCost n := rfl

/-- Precomputation cost `(U : ℝ) * singleQBuildCost Mstar n` for `U` distinct wavenumbers across
`N` congruent square subdomains. -/
noncomputable def allQBuildCost (U Mstar n : ℕ) : ℝ :=
  (U : ℝ) * singleQBuildCost Mstar n

/-- Definitional unfolding of `allQBuildCost`. -/
theorem allQBuildCost_def (U Mstar n : ℕ) :
    allQBuildCost U Mstar n = (U : ℝ) * singleQBuildCost Mstar n := rfl

/-- Reuse savings for uniform wavenumber (`U = 1`): building `Q` is independent of `N`. -/
@[simp, grind =]
theorem allQBuildCost_one (Mstar n : ℕ) :
    allQBuildCost 1 Mstar n = singleQBuildCost Mstar n := by
  simp [allQBuildCost]

/-- Monotonicity of `allQBuildCost` in the number of distinct wavenumbers `U`. -/
theorem allQBuildCost_le_of_le {U₁ U₂ Mstar n : ℕ} (hU : U₁ ≤ U₂) (hn : 1 ≤ n) :
    allQBuildCost U₁ Mstar n ≤ allQBuildCost U₂ Mstar n := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hsingle : 0 ≤ singleQBuildCost Mstar n := by
    dsimp [singleQBuildCost, auxSolveCost]
    positivity
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) hsingle

/-- Runtime auxiliary-problem cost `3 * N * auxSolveCost n` for constructing right-hand sides
(`2 N` solves) and reconstructing local subdomain solutions (`N` solves). -/
noncomputable def runtimeAuxCost (N n : ℕ) : ℝ :=
  3 * (N : ℝ) * auxSolveCost n

/-- Definitional unfolding of `runtimeAuxCost`. -/
theorem runtimeAuxCost_def (N n : ℕ) :
    runtimeAuxCost N n = 3 * (N : ℝ) * auxSolveCost n := rfl

/-- Standard thin Householder QR arithmetic cost `2 * rows * cols ^ 2 - (2 / 3) * cols ^ 3`. -/
noncomputable def householderThinQRCost (rows cols : ℕ) : ℝ :=
  2 * (rows : ℝ) * (cols : ℝ) ^ 2 - (2 / 3 : ℝ) * (cols : ℝ) ^ 3

/-- Definitional unfolding of `householderThinQRCost`. -/
theorem householderThinQRCost_def (rows cols : ℕ) :
    householderThinQRCost rows cols =
      2 * (rows : ℝ) * (cols : ℝ) ^ 2 - (2 / 3 : ℝ) * (cols : ℝ) ^ 3 := rfl

/-- Backsolve operation count `2 * rows * cols + cols ^ 2` for evaluating `R⁻¹ Qᴴ F̄_N` after QR
factorization has been computed. -/
noncomputable def qrBacksolveCost (rows cols : ℕ) : ℝ :=
  2 * (rows : ℝ) * (cols : ℝ) + (cols : ℝ) ^ 2

/-- Definitional unfolding of `qrBacksolveCost`. -/
theorem qrBacksolveCost_def (rows cols : ℕ) :
    qrBacksolveCost rows cols = 2 * (rows : ℝ) * (cols : ℝ) + (cols : ℝ) ^ 2 := rfl

/-- Total runtime arithmetic cost of the MDP solver excluding precomputed `Q^{(i,*,*)}`. -/
noncomputable def mdpTotalRuntimeCost (N gammaCard Mstar n : ℕ) : ℝ :=
  householderThinQRCost (N * gammaCard) (4 * N * Mstar) + runtimeAuxCost N n

/-- Definitional unfolding of `mdpTotalRuntimeCost`. -/
theorem mdpTotalRuntimeCost_def (N gammaCard Mstar n : ℕ) :
    mdpTotalRuntimeCost N gammaCard Mstar n =
      householderThinQRCost (N * gammaCard) (4 * N * Mstar) + runtimeAuxCost N n := rfl

/-- Global FFT-based finite-difference complexity `(n Nd)^2 log(n Nd)` on an `Nd × Nd` square
of `n × n` subdomain grids. -/
noncomputable def globalFFTCost (Nd n : ℕ) : ℝ :=
  ((n * Nd : ℕ) : ℝ) ^ 2 * Real.log ((n * Nd : ℕ) : ℝ)

/-- Definitional unfolding of `globalFFTCost`. -/
theorem globalFFTCost_def (Nd n : ℕ) :
    globalFFTCost Nd n = ((n * Nd : ℕ) : ℝ) ^ 2 * Real.log ((n * Nd : ℕ) : ℝ) := rfl

/-- Global dense LU finite-difference complexity `((n Nd)^2)^3 = (n Nd)^6`. -/
noncomputable def globalDenseLUCost (Nd n : ℕ) : ℝ :=
  ((n * Nd : ℕ) : ℝ) ^ 6

/-- Definitional unfolding of `globalDenseLUCost`. -/
theorem globalDenseLUCost_def (Nd n : ℕ) :
    globalDenseLUCost Nd n = ((n * Nd : ℕ) : ℝ) ^ 6 := rfl

/-- Quantitative nonnegativity and upper bound on the resolved global thin QR cost: whenever
`4 * N * Mstar ≤ N * gammaCard` and `gammaCard ≤ C * n`, we have
`0 ≤ householderThinQRCost (N * gammaCard) (4 * N * Mstar) ≤ 32 * C * N ^ 3 * n * (Mstar) ^ 2`. -/
theorem householderThinQRCost_le {N gammaCard Mstar n : ℕ} {C : ℝ}
    (hrows : 4 * N * Mstar ≤ N * gammaCard)
    (hgamma : (gammaCard : ℝ) ≤ C * (n : ℝ)) :
    0 ≤ householderThinQRCost (N * gammaCard) (4 * N * Mstar) ∧
      householderThinQRCost (N * gammaCard) (4 * N * Mstar) ≤
        32 * C * (N : ℝ) ^ 3 * (n : ℝ) * (Mstar : ℝ) ^ 2 := by
  have hrows_r : (4 * N * Mstar : ℝ) ≤ (N : ℝ) * (gammaCard : ℝ) := by exact_mod_cast hrows
  have hcols_nn : (0 : ℝ) ≤ 4 * (N : ℝ) * (Mstar : ℝ) := by positivity
  have h0 : 0 ≤ householderThinQRCost (N * gammaCard) (4 * N * Mstar) := by
    rw [householderThinQRCost_def]
    push_cast
    nlinarith [sq_nonneg (4 * (N : ℝ) * (Mstar : ℝ))]
  refine ⟨h0, ?_⟩
  rw [householderThinQRCost_def]
  push_cast
  have h1 : 2 * ((N : ℝ) * (gammaCard : ℝ)) * (4 * (N : ℝ) * (Mstar : ℝ)) ^ 2 ≤
      32 * C * (N : ℝ) ^ 3 * (n : ℝ) * (Mstar : ℝ) ^ 2 := by
    calc 2 * ((N : ℝ) * (gammaCard : ℝ)) * (4 * (N : ℝ) * (Mstar : ℝ)) ^ 2
        = 32 * (gammaCard : ℝ) * (N : ℝ) ^ 3 * (Mstar : ℝ) ^ 2 := by ring
      _ ≤ 32 * (C * (n : ℝ)) * (N : ℝ) ^ 3 * (Mstar : ℝ) ^ 2 := by
          gcongr
      _ = 32 * C * (N : ℝ) ^ 3 * (n : ℝ) * (Mstar : ℝ) ^ 2 := by ring
  have h2 : 0 ≤ (2 / 3 : ℝ) * (4 * (N : ℝ) * (Mstar : ℝ)) ^ 3 := by positivity
  linarith

/-- Linear scaling in grid dimension `n` of the Householder thin QR cost (`O(n)`), confirming the
factor-of-2 runtime ratios observed in duct refinements. -/
theorem householderThinQRCost_isBigO_n (N Mstar : ℕ) (gammaCard : ℕ → ℕ) {C : ℝ}
    (hrows : ∀ᶠ n in atTop, 4 * N * Mstar ≤ N * gammaCard n)
    (hgamma : ∀ᶠ n in atTop, (gammaCard n : ℝ) ≤ C * (n : ℝ)) :
    (fun n ↦ householderThinQRCost (N * gammaCard n) (4 * N * Mstar)) =O[atTop]
      fun n ↦ (n : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨32 * C * (N : ℝ) ^ 3 * (Mstar : ℝ) ^ 2, ?_⟩
  filter_upwards [hrows, hgamma] with n hr hg
  obtain ⟨h0, hle⟩ := householderThinQRCost_le hr hg
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  calc householderThinQRCost (N * gammaCard n) (4 * N * Mstar)
      ≤ 32 * C * (N : ℝ) ^ 3 * (n : ℝ) * (Mstar : ℝ) ^ 2 := hle
    _ = 32 * C * (N : ℝ) ^ 3 * (Mstar : ℝ) ^ 2 * (n : ℝ) := by ring

/-- Cubic scaling `O(N^3)` of the Householder thin QR cost in the number of subdomains `N`. -/
theorem householderThinQRCost_isBigO_N_cube (gammaCard Mstar n : ℕ) {C : ℝ}
    (hrows : ∀ᶠ N in atTop, 4 * N * Mstar ≤ N * gammaCard)
    (hgamma : (gammaCard : ℝ) ≤ C * (n : ℝ)) :
    (fun N ↦ householderThinQRCost (N * gammaCard) (4 * N * Mstar)) =O[atTop]
      fun N ↦ (N : ℝ) ^ 3 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨32 * C * (n : ℝ) * (Mstar : ℝ) ^ 2, ?_⟩
  filter_upwards [hrows] with N hr
  obtain ⟨h0, hle⟩ := householderThinQRCost_le hr hgamma
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg N) 3)]
  calc householderThinQRCost (N * gammaCard) (4 * N * Mstar)
      ≤ 32 * C * (N : ℝ) ^ 3 * (n : ℝ) * (Mstar : ℝ) ^ 2 := hle
    _ = 32 * C * (n : ℝ) * (Mstar : ℝ) ^ 2 * (N : ℝ) ^ 3 := by ring

/-- Quadratic-times-linear scaling `O(N^2 n)` of the reused QR backsolve `R⁻¹ Qᴴ F̄_N` for fixed
`M^*` and `|γ| ≤ C n`. -/
theorem qrBacksolveCost_isBigO_N_sq_n (Mstar : ℕ) {C : ℝ}
    (gammaCard : ℕ → ℕ) (hgamma : ∀ n, (gammaCard n : ℝ) ≤ C * (n : ℝ)) :
    (fun p : ℕ × ℕ ↦ qrBacksolveCost (p.1 * gammaCard p.2) (4 * p.1 * Mstar)) =O[atTop]
      fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 * C * (Mstar : ℝ) + 16 * (Mstar : ℝ) ^ 2, ?_⟩
  refine eventually_atTop.2 ⟨(1, 1), fun ⟨N, n⟩ ⟨hN, hn⟩ ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn : 0 ≤ qrBacksolveCost (N * gammaCard n) (4 * N * Mstar) := by
    rw [qrBacksolveCost_def]; positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  rw [qrBacksolveCost_def]
  push_cast
  have h1 : 2 * ((N : ℝ) * (gammaCard n : ℝ)) * (4 * (N : ℝ) * (Mstar : ℝ)) ≤
      8 * C * (Mstar : ℝ) * ((N : ℝ) ^ 2 * (n : ℝ)) := by
    calc 2 * ((N : ℝ) * (gammaCard n : ℝ)) * (4 * (N : ℝ) * (Mstar : ℝ))
        = 8 * (gammaCard n : ℝ) * (Mstar : ℝ) * (N : ℝ) ^ 2 := by ring
      _ ≤ 8 * (C * (n : ℝ)) * (Mstar : ℝ) * (N : ℝ) ^ 2 := by gcongr; exact hgamma n
      _ = 8 * C * (Mstar : ℝ) * ((N : ℝ) ^ 2 * (n : ℝ)) := by ring
  have h2 : (4 * (N : ℝ) * (Mstar : ℝ)) ^ 2 ≤ 16 * (Mstar : ℝ) ^ 2 * ((N : ℝ) ^ 2 * (n : ℝ)) := by
    calc (4 * (N : ℝ) * (Mstar : ℝ)) ^ 2
        = 16 * (Mstar : ℝ) ^ 2 * ((N : ℝ) ^ 2 * 1) := by ring
      _ ≤ 16 * (Mstar : ℝ) ^ 2 * ((N : ℝ) ^ 2 * (n : ℝ)) := by gcongr
  linarith

/-- Lower comparison of the square-domain complexity sandwich: for all `n ≥ 2` and `Nd ≥ 1`,
the global FFT finite-difference cost `(n Nd)^2 log(n Nd)` is bounded by twice the MDP model
complexity `n Nd^6 + n^2 Nd^2 log n`. -/
theorem globalFFTCost_le_mdpModelRate {Nd n : ℕ} (hNd : 1 ≤ Nd) (hn : 2 ≤ n) :
    globalFFTCost Nd n ≤
      2 * ((n : ℝ) * (Nd : ℝ) ^ 6 + (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hNd_pos : (0 : ℝ) < (Nd : ℝ) := by exact_mod_cast (by omega : 0 < Nd)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hNd1 : (1 : ℝ) ≤ (Nd : ℝ) := by exact_mod_cast hNd
  have hlog_n : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlog_Nd : 0 ≤ Real.log (Nd : ℝ) := Real.log_nonneg hNd1
  rw [globalFFTCost_def]
  push_cast
  rw [Real.log_mul hn_pos.ne' hNd_pos.ne']
  have hexp : ((n : ℝ) * (Nd : ℝ)) ^ 2 * (Real.log (n : ℝ) + Real.log (Nd : ℝ)) =
      (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (n : ℝ) +
        (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (Nd : ℝ) := by ring
  rw [hexp]
  rcases le_or_gt Nd n with hle | hgt
  · have hlog_le : Real.log (Nd : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hNd_pos (by exact_mod_cast hle)
    have hterm : (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (Nd : ℝ) ≤
        (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (n : ℝ) := by gcongr
    have hnn : 0 ≤ (n : ℝ) * (Nd : ℝ) ^ 6 := by positivity
    linarith
  · have hn_lt : (n : ℝ) ≤ (Nd : ℝ) := by exact_mod_cast hgt.le
    have hlog_Nd_le : Real.log (Nd : ℝ) ≤ (Nd : ℝ) := Real.log_le_self hNd_pos.le
    have hpow4 : (Nd : ℝ) ^ 2 * (Nd : ℝ) ≤ (Nd : ℝ) ^ 5 := by
      calc (Nd : ℝ) ^ 2 * (Nd : ℝ) = (Nd : ℝ) ^ 3 * 1 ^ 2 := by ring
        _ ≤ (Nd : ℝ) ^ 3 * (Nd : ℝ) ^ 2 := by gcongr
        _ = (Nd : ℝ) ^ 5 := by ring
    have hterm : (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (Nd : ℝ) ≤ (n : ℝ) * (Nd : ℝ) ^ 6 := by
      calc (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (Nd : ℝ)
          = (n : ℝ) * ((n : ℝ) * ((Nd : ℝ) ^ 2 * Real.log (Nd : ℝ))) := by ring
        _ ≤ (n : ℝ) * ((Nd : ℝ) * ((Nd : ℝ) ^ 2 * (Nd : ℝ))) := by gcongr
        _ ≤ (n : ℝ) * ((Nd : ℝ) * (Nd : ℝ) ^ 5) := by gcongr
        _ = (n : ℝ) * (Nd : ℝ) ^ 6 := by ring
    have hnn : 0 ≤ (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
    have hnn2 : 0 ≤ (n : ℝ) * (Nd : ℝ) ^ 6 := by positivity
    linarith

/-- Upper comparison of the square-domain complexity sandwich: for all `n ≥ 2` and `Nd ≥ 1`,
the MDP model complexity `n Nd^6 + n^2 Nd^2 log n` is bounded by twice the global dense LU
finite-difference complexity `(n Nd)^6`. -/
theorem mdpModelRate_le_globalDenseLUCost {Nd n : ℕ} (hNd : 1 ≤ Nd) (hn : 2 ≤ n) :
    (n : ℝ) * (Nd : ℝ) ^ 6 + (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (n : ℝ) ≤
      2 * globalDenseLUCost Nd n := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hNd1 : (1 : ℝ) ≤ (Nd : ℝ) := by exact_mod_cast hNd
  have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) := Real.log_le_self (by positivity)
  rw [globalDenseLUCost_def]
  push_cast
  have h1 : (n : ℝ) * (Nd : ℝ) ^ 6 ≤ (n : ℝ) ^ 6 * (Nd : ℝ) ^ 6 := by
    have hp : (n : ℝ) ≤ (n : ℝ) ^ 6 := by
      calc (n : ℝ) = (n : ℝ) * 1 ^ 5 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 5 := by gcongr
        _ = (n : ℝ) ^ 6 := by ring
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have h2 : (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (n : ℝ) ≤ (n : ℝ) ^ 6 * (Nd : ℝ) ^ 6 := by
    have hn3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := by
      calc (n : ℝ) ^ 3 = (n : ℝ) ^ 3 * 1 ^ 3 := by ring
        _ ≤ (n : ℝ) ^ 3 * (n : ℝ) ^ 3 := by gcongr
        _ = (n : ℝ) ^ 6 := by ring
    have hNd2 : (Nd : ℝ) ^ 2 ≤ (Nd : ℝ) ^ 6 := by
      calc (Nd : ℝ) ^ 2 = (Nd : ℝ) ^ 2 * 1 ^ 4 := by ring
        _ ≤ (Nd : ℝ) ^ 2 * (Nd : ℝ) ^ 4 := by gcongr
        _ = (Nd : ℝ) ^ 6 := by ring
    calc (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * Real.log (n : ℝ)
        ≤ (n : ℝ) ^ 2 * (Nd : ℝ) ^ 2 * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ 3 * (Nd : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 6 * (Nd : ℝ) ^ 6 := mul_le_mul hn3 hNd2 (by positivity) (by positivity)
  have hmul : ((n : ℝ) * (Nd : ℝ)) ^ 6 = (n : ℝ) ^ 6 * (Nd : ℝ) ^ 6 := by ring
  rw [hmul]
  linarith

end Papers.arxiv_2103_12172
