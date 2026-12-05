module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brown, "Cantilevered, Rectangular
   Plate Dynamics by Finite Difference Methods", arXiv:2110.03503,
   https://arxiv.org/abs/2110.03503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredExpansion.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 13-Point Biharmonic Stencil and Edge Ghost-Node Formulas

This module formalizes the spatial finite-difference grid, the 13-point biharmonic stencil, and
the interior-edge ghost-node equations from Benjamin Brown, *Cantilevered, Rectangular Plate
Dynamics by Finite Difference Methods* (`arXiv:2110.03503`):

1. **Rectangular finite-difference grid** (Section 1.2 and Section 6): `RectGrid`, grid validity
   `RectGrid.IsValid`, mesh spacings `RectGrid.dx` and `RectGrid.dy`, physical node coordinates
   `RectGrid.nodeCoord`, positivity of mesh spacings, and boundary coordinate formulas.
2. **13-point cardinal biharmonic stencil** (Section 1.2): `Stencil13`, `stencil13OfGrid`, the
   5-point Laplacian `discreteLaplacian2D`, the 13-point biharmonic operator
   `discreteBiharmonic13`, stencil evaluation `stencil13Biharmonic`, isotropic weights
   `discreteBiharmonic13_isotropic`, linearity, and exact fourth-order polynomial consistency
   `discreteBiharmonic13_poly4`.
3. **Clamped edge ghost point** (Section 2.1): `clampedGhostResidual` and the reflection
   characterization `E = W` (`clampedGhostResidual_eq_zero_iff`).
4. **First-row free-edge ghost points** (Section 2.2.1): `freeEdgeMomentResidualNS`, exact
   repaired formulas `freeEdgeFirstGhostS`, `freeEdgeFirstGhostN`, and `freeEdgeFirstGhostE`,
   equivalence theorems, and comparison with the unscaled source display.
5. **Second-row free-edge ghost points** (Section 2.2.2): `freeEdgeShearResidualNS`, exact
   repaired formulas `freeEdgeSecondGhostSS`, `freeEdgeSecondGhostNN`, and `freeEdgeSecondGhostEE`,
   equivalence theorems, and comparison with the unscaled source display.

## Main declarations

* `Papers.arxiv_2110_03503.RectGrid`, `Papers.arxiv_2110_03503.RectGrid.IsValid`,
  `Papers.arxiv_2110_03503.RectGrid.dx`, `Papers.arxiv_2110_03503.RectGrid.dy`,
  `Papers.arxiv_2110_03503.RectGrid.nodeCoord`.
* `Papers.arxiv_2110_03503.Stencil13`, `Papers.arxiv_2110_03503.stencil13OfGrid`,
  `Papers.arxiv_2110_03503.discreteLaplacian2D`,
  `Papers.arxiv_2110_03503.discreteBiharmonic13`,
  `Papers.arxiv_2110_03503.stencil13Biharmonic`,
  `Papers.arxiv_2110_03503.discreteBiharmonic13_eq_stencil`,
  `Papers.arxiv_2110_03503.discreteBiharmonic13_isotropic`,
  `Papers.arxiv_2110_03503.discreteBiharmonic13_poly4`.
* `Papers.arxiv_2110_03503.clampedGhostResidual`,
  `Papers.arxiv_2110_03503.clampedGhostResidual_eq_zero_iff`.
* `Papers.arxiv_2110_03503.freeEdgeMomentResidualNS`,
  `Papers.arxiv_2110_03503.freeEdgeFirstGhostS`,
  `Papers.arxiv_2110_03503.freeEdgeFirstGhostN`,
  `Papers.arxiv_2110_03503.freeEdgeMomentResidualNS_eq_zero_iff_S`,
  `Papers.arxiv_2110_03503.freeEdgeFirstGhostS_sub_paper`.
* `Papers.arxiv_2110_03503.freeEdgeShearResidualNS`,
  `Papers.arxiv_2110_03503.freeEdgeSecondGhostSS`,
  `Papers.arxiv_2110_03503.freeEdgeSecondGhostNN`,
  `Papers.arxiv_2110_03503.freeEdgeShearResidualNS_eq_zero_iff_SS`,
  `Papers.arxiv_2110_03503.freeEdgeSecondGhostSS_sub_paper`.

## Source correspondence

`main.tex` (`arXiv:2110.03503`):
* Section 1.2 and Section 6 (`Table 1`): `RectGrid`, `RectGrid.IsValid`, `RectGrid.dx`,
  `RectGrid.dy`, `RectGrid.nodeCoord`.
* Section 1.2 (`fig:stencil`): `Stencil13`, `stencil13OfGrid`, `discreteLaplacian2D`,
  `discreteBiharmonic13`, `stencil13Biharmonic`, `discreteBiharmonic13_isotropic`.
* Section 2.1: `clampedGhostResidual`, `clampedGhostResidual_eq_zero_iff`.
* Section 2.2.1: `freeEdgeMomentResidualNS`, `freeEdgeFirstGhostS`, `freeEdgeFirstGhostN`,
  `freeEdgeMomentResidualE`, `freeEdgeFirstGhostE`, `freeEdgeMomentResidualNS_eq_zero_iff_S`.
* Section 2.2.2: `freeEdgeShearResidualNS`, `freeEdgeSecondGhostSS`, `freeEdgeSecondGhostNN`,
  `freeEdgeShearResidualE`, `freeEdgeSecondGhostEE`, `freeEdgeShearResidualNS_eq_zero_iff_SS`.

## Formalization Notes

1. In Section 2.2.1 of `arXiv:2110.03503`, solving the discrete bending-moment equation
   `ν (W - 2 O + E) / dx^2 + (N - 2 O + S) / dy^2 = g_1(x, y)` for the southern ghost node `S`
   yields `+ g_1(x, y) * dy^2`, whereas the displayed formula omits the factor `dy^2` and writes
   `+ g_1(x, y)` (`freeEdgeFirstGhostS_sub_paper`).
2. In Section 2.2.2 of `arXiv:2110.03503`, solving the discrete shear equation
   `(SS - 2 S + 2 N - NN) / (2 dy^3) + (2 - ν) (SE - NE - 2 S + 2 N + SW - NW) / (2 dx^2 dy) =`
   `h_1(x, y)` for the second-row southern ghost node `SS` yields `+ 2 * dy^3 * h_1(x, y)`,
   whereas the displayed formula omits the factor `2 * dy^3` and writes `+ h_1(x, y)`
   (`freeEdgeSecondGhostSS_sub_paper`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_03503

/-! ### 1. Rectangular Finite-Difference Grid -/

section Grid

/-- Rectangular finite-difference mesh parameters for a plate of dimensions `Lx × Ly` with
`Nx × Ny` grid nodes. -/
@[ext] structure RectGrid where
  /-- Length of the rectangular plate in the `x`-direction. -/
  Lx : ℝ
  /-- Length of the rectangular plate in the `y`-direction. -/
  Ly : ℝ
  /-- Number of mesh points in the `x`-direction. -/
  Nx : ℕ
  /-- Number of mesh points in the `y`-direction. -/
  Ny : ℕ

/-- Admissibility predicate for a rectangular finite-difference grid: positive side lengths and at
least two mesh points along each axis so that mesh spacings are well-defined and positive. -/
def RectGrid.IsValid (g : RectGrid) : Prop :=
  0 < g.Lx ∧ 0 < g.Ly ∧ 2 ≤ g.Nx ∧ 2 ≤ g.Ny

theorem RectGrid.IsValid_def (g : RectGrid) :
    g.IsValid ↔ 0 < g.Lx ∧ 0 < g.Ly ∧ 2 ≤ g.Nx ∧ 2 ≤ g.Ny := Iff.rfl

/-- Horizontal mesh spacing `dx = Lx / (Nx - 1)`. -/
def RectGrid.dx (g : RectGrid) : ℝ :=
  g.Lx / ((g.Nx : ℝ) - 1)

theorem RectGrid.dx_def (g : RectGrid) :
    g.dx = g.Lx / ((g.Nx : ℝ) - 1) := rfl

/-- Vertical mesh spacing `dy = Ly / (Ny - 1)`. -/
def RectGrid.dy (g : RectGrid) : ℝ :=
  g.Ly / ((g.Ny : ℝ) - 1)

theorem RectGrid.dy_def (g : RectGrid) :
    g.dy = g.Ly / ((g.Ny : ℝ) - 1) := rfl

/-- Physical coordinates `(i * dx, j * dy)` of the grid node indexed by `(i, j) : ℤ × ℤ`. -/
def RectGrid.nodeCoord (g : RectGrid) (i j : ℤ) : ℝ × ℝ :=
  ((i : ℝ) * g.dx, (j : ℝ) * g.dy)

theorem RectGrid.nodeCoord_def (g : RectGrid) (i j : ℤ) :
    g.nodeCoord i j = ((i : ℝ) * g.dx, (j : ℝ) * g.dy) := rfl

/-- Positive horizontal mesh spacing on any valid rectangular grid. -/
theorem RectGrid.dx_pos {g : RectGrid} (hg : g.IsValid) : 0 < g.dx := by
  rcases hg with ⟨hLx, _, hNx, _⟩
  have hNx' : (2 : ℝ) ≤ (g.Nx : ℝ) := by exact_mod_cast hNx
  exact div_pos hLx (by linarith)

/-- Positive vertical mesh spacing on any valid rectangular grid. -/
theorem RectGrid.dy_pos {g : RectGrid} (hg : g.IsValid) : 0 < g.dy := by
  rcases hg with ⟨_, hLy, _, hNy⟩
  have hNy' : (2 : ℝ) ≤ (g.Ny : ℝ) := by exact_mod_cast hNy
  exact div_pos hLy (by linarith)

/-- Physical coordinates along the western boundary `i = 0`. -/
@[simp, grind =] theorem RectGrid.nodeCoord_west (g : RectGrid) (j : ℤ) :
    g.nodeCoord 0 j = (0, (j : ℝ) * g.dy) := by
  simp [RectGrid.nodeCoord]

/-- Physical coordinates along the eastern boundary `i = Nx - 1`. -/
theorem RectGrid.nodeCoord_east {g : RectGrid} (hg : g.IsValid) (j : ℤ) :
    g.nodeCoord ((g.Nx : ℤ) - 1) j = (g.Lx, (j : ℝ) * g.dy) := by
  rcases hg with ⟨_, _, hNx, _⟩
  have hNx' : (2 : ℝ) ≤ (g.Nx : ℝ) := by exact_mod_cast hNx
  have hne : (g.Nx : ℝ) - 1 ≠ 0 := by linarith
  simp only [RectGrid.nodeCoord, RectGrid.dx, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [mul_div_cancel₀ g.Lx hne]

/-- Physical coordinates along the southern boundary `j = 0`. -/
@[simp, grind =] theorem RectGrid.nodeCoord_south (g : RectGrid) (i : ℤ) :
    g.nodeCoord i 0 = ((i : ℝ) * g.dx, 0) := by
  simp [RectGrid.nodeCoord]

/-- Physical coordinates along the northern boundary `j = Ny - 1`. -/
theorem RectGrid.nodeCoord_north {g : RectGrid} (hg : g.IsValid) (i : ℤ) :
    g.nodeCoord i ((g.Ny : ℤ) - 1) = ((i : ℝ) * g.dx, g.Ly) := by
  rcases hg with ⟨_, _, _, hNy⟩
  have hNy' : (2 : ℝ) ≤ (g.Ny : ℝ) := by exact_mod_cast hNy
  have hne : (g.Ny : ℝ) - 1 ≠ 0 := by linarith
  simp only [RectGrid.nodeCoord, RectGrid.dy, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [mul_div_cancel₀ g.Ly hne]

/-- Uniform rectangular mesh with `N` nodes in each direction. -/
def RectGrid.uniform (Lx Ly : ℝ) (N : ℕ) : RectGrid :=
  ⟨Lx, Ly, N, N⟩

/-- Any uniform mesh with positive side lengths and `N ≥ 2` is valid. -/
theorem RectGrid.uniform_isValid {Lx Ly : ℝ} {N : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hN : 2 ≤ N) :
    (RectGrid.uniform Lx Ly N).IsValid :=
  ⟨hLx, hLy, hN, hN⟩

end Grid

/-! ### 2. 13-Point Cardinal Biharmonic Stencil -/

section BiharmonicStencil

/-- Cardinal values of the 13-point biharmonic finite-difference stencil centered at `O`. -/
@[ext] structure Stencil13 where
  /-- Center node `(i, j)`. -/
  O : ℝ
  /-- North neighbor `(i, j + 1)`. -/
  N : ℝ
  /-- Second north neighbor `(i, j + 2)`. -/
  NN : ℝ
  /-- South neighbor `(i, j - 1)`. -/
  S : ℝ
  /-- Second south neighbor `(i, j - 2)`. -/
  SS : ℝ
  /-- Second west neighbor `(i - 2, j)`. -/
  WW : ℝ
  /-- West neighbor `(i - 1, j)`. -/
  W : ℝ
  /-- East neighbor `(i + 1, j)`. -/
  E : ℝ
  /-- Second east neighbor `(i + 2, j)`. -/
  EE : ℝ
  /-- Northwest neighbor `(i - 1, j + 1)`. -/
  NW : ℝ
  /-- Northeast neighbor `(i + 1, j + 1)`. -/
  NE : ℝ
  /-- Southwest neighbor `(i - 1, j - 1)`. -/
  SW : ℝ
  /-- Southeast neighbor `(i + 1, j - 1)`. -/
  SE : ℝ

/-- Extracts the 13 cardinal stencil values of a grid function `u : ℤ × ℤ → ℝ` around `(i, j)`. -/
def stencil13OfGrid (u : ℤ × ℤ → ℝ) (i j : ℤ) : Stencil13 where
  O := u (i, j)
  N := u (i, j + 1)
  NN := u (i, j + 2)
  S := u (i, j - 1)
  SS := u (i, j - 2)
  WW := u (i - 2, j)
  W := u (i - 1, j)
  E := u (i + 1, j)
  EE := u (i + 2, j)
  NW := u (i - 1, j + 1)
  NE := u (i + 1, j + 1)
  SW := u (i - 1, j - 1)
  SE := u (i + 1, j - 1)

theorem stencil13OfGrid_def (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    stencil13OfGrid u i j =
      { O := u (i, j), N := u (i, j + 1), NN := u (i, j + 2),
        S := u (i, j - 1), SS := u (i, j - 2), WW := u (i - 2, j),
        W := u (i - 1, j), E := u (i + 1, j), EE := u (i + 2, j),
        NW := u (i - 1, j + 1), NE := u (i + 1, j + 1),
        SW := u (i - 1, j - 1), SE := u (i + 1, j - 1) } := rfl

/-- Standard 5-point centered finite-difference Laplacian on a rectangular grid with spacings
`(dx, dy)`. -/
def discreteLaplacian2D (dx dy : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  NumericalAnalysis.gridEvenDiffX 1 u ij / dx ^ 2 +
    NumericalAnalysis.gridEvenDiffY 1 u ij / dy ^ 2

theorem discreteLaplacian2D_def (dx dy : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    discreteLaplacian2D dx dy u ij =
      NumericalAnalysis.gridEvenDiffX 1 u ij / dx ^ 2 +
        NumericalAnalysis.gridEvenDiffY 1 u ij / dy ^ 2 := rfl

/-- Expanded 5-point formula for `discreteLaplacian2D` at `(i, j)`. -/
theorem discreteLaplacian2D_apply (dx dy : ℝ) (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    discreteLaplacian2D dx dy u (i, j) =
      (u (i + 1, j) - 2 * u (i, j) + u (i - 1, j)) / dx ^ 2 +
        (u (i, j + 1) - 2 * u (i, j) + u (i, j - 1)) / dy ^ 2 := by
  simp only [discreteLaplacian2D, NumericalAnalysis.gridEvenDiffX_one,
    NumericalAnalysis.gridEvenDiffY_one]

/-- Standard 13-point centered finite-difference biharmonic operator on a rectangular grid with
spacings `(dx, dy)`. -/
def discreteBiharmonic13 (dx dy : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  NumericalAnalysis.gridEvenDiffX 2 u ij / dx ^ 4 +
    2 * NumericalAnalysis.gridEvenDiffX 1 (NumericalAnalysis.gridEvenDiffY 1 u) ij /
      (dx ^ 2 * dy ^ 2) +
    NumericalAnalysis.gridEvenDiffY 2 u ij / dy ^ 4

theorem discreteBiharmonic13_def (dx dy : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    discreteBiharmonic13 dx dy u ij =
      NumericalAnalysis.gridEvenDiffX 2 u ij / dx ^ 4 +
        2 * NumericalAnalysis.gridEvenDiffX 1 (NumericalAnalysis.gridEvenDiffY 1 u) ij /
          (dx ^ 2 * dy ^ 2) +
        NumericalAnalysis.gridEvenDiffY 2 u ij / dy ^ 4 := rfl

/-- Evaluates the anisotropic 13-point biharmonic stencil on cardinal values `s : Stencil13`. -/
def stencil13Biharmonic (dx dy : ℝ) (s : Stencil13) : ℝ :=
  (s.EE - 4 * s.E + 6 * s.O - 4 * s.W + s.WW) / dx ^ 4 +
    2 * (4 * s.O - 2 * (s.N + s.S + s.E + s.W) + (s.NE + s.NW + s.SE + s.SW)) /
      (dx ^ 2 * dy ^ 2) +
    (s.NN - 4 * s.N + 6 * s.O - 4 * s.S + s.SS) / dy ^ 4

theorem stencil13Biharmonic_def (dx dy : ℝ) (s : Stencil13) :
    stencil13Biharmonic dx dy s =
      (s.EE - 4 * s.E + 6 * s.O - 4 * s.W + s.WW) / dx ^ 4 +
        2 * (4 * s.O - 2 * (s.N + s.S + s.E + s.W) + (s.NE + s.NW + s.SE + s.SW)) /
          (dx ^ 2 * dy ^ 2) +
        (s.NN - 4 * s.N + 6 * s.O - 4 * s.S + s.SS) / dy ^ 4 := rfl

/-- Equivalence between `discreteBiharmonic13` on a grid function and `stencil13Biharmonic` on the
extracted 13-point cardinal stencil. -/
theorem discreteBiharmonic13_eq_stencil (dx dy : ℝ) (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    discreteBiharmonic13 dx dy u (i, j) =
      stencil13Biharmonic dx dy (stencil13OfGrid u i j) := by
  simp only [discreteBiharmonic13, stencil13Biharmonic, stencil13OfGrid,
    NumericalAnalysis.gridEvenDiffX_two, NumericalAnalysis.gridEvenDiffY_two,
    NumericalAnalysis.gridEvenDiffX_one, NumericalAnalysis.gridEvenDiffY_one]
  congr 1
  congr 1
  congr 1
  ring

/-- The 13-point biharmonic operator equals the twice-iterated 5-point discrete Laplacian. -/
theorem discreteBiharmonic13_eq_iterated_laplacian (dx dy : ℝ) (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    discreteBiharmonic13 dx dy u (i, j) =
      discreteLaplacian2D dx dy (discreteLaplacian2D dx dy u) (i, j) := by
  simp only [discreteBiharmonic13, discreteLaplacian2D, NumericalAnalysis.gridEvenDiffX_two,
    NumericalAnalysis.gridEvenDiffY_two, NumericalAnalysis.gridEvenDiffX_one,
    NumericalAnalysis.gridEvenDiffY_one, add_assoc, one_add_one_eq_two, div_eq_mul_inv, mul_inv]
  ring

/-- Isotropic (`dx = h`, `dy = h`) 13-point biharmonic weights `(20, -8, 2, 1)` scaled
by `h ^ 4`. -/
theorem discreteBiharmonic13_isotropic {h : ℝ} (hh : h ≠ 0) (u : ℤ × ℤ → ℝ) (i j : ℤ) :
    let s := stencil13OfGrid u i j
    h ^ 4 * discreteBiharmonic13 h h u (i, j) =
      20 * s.O - 8 * (s.N + s.S + s.E + s.W) + 2 * (s.NE + s.NW + s.SE + s.SW) +
        (s.NN + s.SS + s.EE + s.WW) := by
  rw [discreteBiharmonic13_eq_stencil]
  dsimp only [stencil13Biharmonic]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hh4 : h ^ 4 ≠ 0 := pow_ne_zero 4 hh
  have hprod : h ^ 2 * h ^ 2 = h ^ 4 := by ring
  rw [hprod]
  field_simp [hh4]
  ring

/-- Additivity of `discreteBiharmonic13`. -/
@[simp] theorem discreteBiharmonic13_add (dx dy : ℝ) (u v : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    discreteBiharmonic13 dx dy (fun p ↦ u p + v p) ij =
      discreteBiharmonic13 dx dy u ij + discreteBiharmonic13 dx dy v ij := by
  have hY : NumericalAnalysis.gridEvenDiffY 1 (fun p ↦ u p + v p) =
      fun p ↦ NumericalAnalysis.gridEvenDiffY 1 u p + NumericalAnalysis.gridEvenDiffY 1 v p :=
    funext fun p ↦ NumericalAnalysis.gridEvenDiffY_add 1 u v p
  simp only [discreteBiharmonic13, hY, NumericalAnalysis.gridEvenDiffX_add,
    NumericalAnalysis.gridEvenDiffY_add, div_eq_mul_inv, mul_inv]
  ring

/-- Scalar homogeneity of `discreteBiharmonic13`. -/
@[simp] theorem discreteBiharmonic13_smul (dx dy c : ℝ) (u : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    discreteBiharmonic13 dx dy (fun p ↦ c * u p) ij =
      c * discreteBiharmonic13 dx dy u ij := by
  have hY : NumericalAnalysis.gridEvenDiffY 1 (fun p ↦ c * u p) =
      fun p ↦ c * NumericalAnalysis.gridEvenDiffY 1 u p :=
    funext fun p ↦ NumericalAnalysis.gridEvenDiffY_smul 1 c u p
  simp only [discreteBiharmonic13, hY, NumericalAnalysis.gridEvenDiffX_smul,
    NumericalAnalysis.gridEvenDiffY_smul, div_eq_mul_inv, mul_inv]
  ring

private theorem discreteBiharmonic13_sum {ι : Type*} (s : Finset ι) (dx dy : ℝ)
    (f : ι → ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    discreteBiharmonic13 dx dy (fun p ↦ ∑ k ∈ s, f k p) ij =
      ∑ k ∈ s, discreteBiharmonic13 dx dy (f k) ij := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hY0 : NumericalAnalysis.gridEvenDiffY 1 (fun _ : ℤ × ℤ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext fun p ↦ by
        simp only [NumericalAnalysis.gridEvenDiffY_def,
          NumericalAnalysis.evenCenteredDiff_const (le_refl 1)]
    have hX0 : NumericalAnalysis.gridEvenDiffX 1 (fun _ : ℤ × ℤ ↦ (0 : ℝ)) ij = 0 := by
      simp only [NumericalAnalysis.gridEvenDiffX_def,
        NumericalAnalysis.evenCenteredDiff_const (le_refl 1)]
    simp only [Finset.sum_empty, discreteBiharmonic13, hY0, hX0,
      NumericalAnalysis.gridEvenDiffX_def, NumericalAnalysis.gridEvenDiffY_def,
      NumericalAnalysis.evenCenteredDiff_const (by decide : 1 ≤ 2), zero_div, mul_zero, add_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, discreteBiharmonic13_add, ih]

private theorem discreteBiharmonic13_monomial {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    {a b : ℕ} (hab : a + b ≤ 4) (i j : ℤ) :
    discreteBiharmonic13 dx dy
      (fun ij ↦ ((ij.1 : ℝ) * dx) ^ a * ((ij.2 : ℝ) * dy) ^ b) (i, j) =
      if a = 4 ∧ b = 0 then 24
      else if a = 2 ∧ b = 2 then 8
      else if a = 0 ∧ b = 4 then 24
      else 0 := by
  rw [discreteBiharmonic13_eq_stencil]
  simp only [stencil13Biharmonic, stencil13OfGrid, Int.cast_add, Int.cast_sub, Int.cast_one,
    Int.cast_ofNat]
  have hdx4 : dx ^ 4 ≠ 0 := pow_ne_zero 4 hdx
  have hdy4 : dy ^ 4 ≠ 0 := pow_ne_zero 4 hdy
  have hdxdy : dx ^ 2 * dy ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hdx) (pow_ne_zero 2 hdy)
  have ha : a < 5 := by omega
  have hb : b < 5 := by omega
  interval_cases a <;> interval_cases b <;> simp at hab ⊢ <;>
    field_simp [hdx4, hdy4, hdxdy] <;> ring

/-- Exact fourth-order polynomial consistency of the 13-point biharmonic operator: for any
bivariate polynomial `P(x, y) = ∑_{a+b ≤ 4} c a b * x ^ a * y ^ b` of total degree at most `4`,
`discreteBiharmonic13` reproduces `24 * c 4 0 + 8 * c 2 2 + 24 * c 0 4` at `(i, j)`. -/
theorem discreteBiharmonic13_poly4 {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (c : ℕ → ℕ → ℝ) (i j : ℤ) :
    discreteBiharmonic13 dx dy
      (fun ij ↦ ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range (5 - a),
        c a b * ((ij.1 : ℝ) * dx) ^ a * ((ij.2 : ℝ) * dy) ^ b) (i, j) =
      24 * c 4 0 + 8 * c 2 2 + 24 * c 0 4 := by
  have hrewrite :
      (fun ij : ℤ × ℤ ↦ ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range (5 - a),
        c a b * ((ij.1 : ℝ) * dx) ^ a * ((ij.2 : ℝ) * dy) ^ b) =
      (fun ij : ℤ × ℤ ↦ ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range (5 - a),
        c a b * (((ij.1 : ℝ) * dx) ^ a * ((ij.2 : ℝ) * dy) ^ b)) := by
    ext ij; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrewrite, discreteBiharmonic13_sum]
  have hinner : ∀ a ∈ Finset.range 5,
      discreteBiharmonic13 dx dy (fun ij ↦ ∑ b ∈ Finset.range (5 - a),
        c a b * (((ij.1 : ℝ) * dx) ^ a * ((ij.2 : ℝ) * dy) ^ b)) (i, j) =
      ∑ b ∈ Finset.range (5 - a), c a b *
        (if a = 4 ∧ b = 0 then 24 else if a = 2 ∧ b = 2 then 8
         else if a = 0 ∧ b = 4 then 24 else 0) := by
    intro a ha
    rw [discreteBiharmonic13_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [discreteBiharmonic13_smul, discreteBiharmonic13_monomial hdx hdy]
    rw [Finset.mem_range] at ha hb
    omega
  rw [Finset.sum_congr rfl hinner]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

/-- Annihilation of bivariate polynomials of total degree at most `3` by `discreteBiharmonic13`. -/
theorem discreteBiharmonic13_poly3 {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (c : ℕ → ℕ → ℝ) (i j : ℤ) :
    discreteBiharmonic13 dx dy
      (fun ij ↦ ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range (4 - a),
        c a b * ((ij.1 : ℝ) * dx) ^ a * ((ij.2 : ℝ) * dy) ^ b) (i, j) = 0 := by
  let c' : ℕ → ℕ → ℝ := fun a b ↦ if a + b ≤ 3 then c a b else 0
  have hpoly := discreteBiharmonic13_poly4 hdx hdy c' i j
  have hsum_eq :
      (fun ij : ℤ × ℤ ↦ ∑ a ∈ Finset.range 4, ∑ b ∈ Finset.range (4 - a),
        c a b * ((ij.1 : ℝ) * dx) ^ a * ((ij.2 : ℝ) * dy) ^ b) =
      (fun ij : ℤ × ℤ ↦ ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range (5 - a),
        c' a b * ((ij.1 : ℝ) * dx) ^ a * ((ij.2 : ℝ) * dy) ^ b) := by
    ext ij
    conv_rhs => rw [Finset.sum_range_succ]
    have h4 : ∑ b ∈ Finset.range (5 - 4),
        c' 4 b * ((ij.1 : ℝ) * dx) ^ 4 * ((ij.2 : ℝ) * dy) ^ b = 0 := by
      simp [c']
    rw [h4, add_zero]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    have hsub : 5 - a = (4 - a) + 1 := by omega
    rw [hsub, Finset.sum_range_succ]
    have hlast : c' a (4 - a) = 0 := by simp only [c']; rw [ite_eq_right (by omega)]
    rw [hlast, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_range] at hb
    have hle : c' a b = c a b := by simp only [c']; rw [ite_eq_left (by omega)]
    rw [hle]
  rw [hsum_eq, hpoly]
  simp [c']

end BiharmonicStencil

/-! ### 3. Clamped Edge Ghost Point -/

section ClampedEdge

/-- Centered first-order normal-derivative residual `(E - W) / (2 * dx)` at a clamped boundary
node. -/
def clampedGhostResidual (dx W E : ℝ) : ℝ :=
  (E - W) / (2 * dx)

theorem clampedGhostResidual_def (dx W E : ℝ) :
    clampedGhostResidual dx W E = (E - W) / (2 * dx) := rfl

/-- Characterization of the clamped-edge ghost-node condition: when `dx ≠ 0`, the centered normal
derivative vanishes if and only if `E = W`. -/
theorem clampedGhostResidual_eq_zero_iff {dx : ℝ} (hdx : dx ≠ 0) (W E : ℝ) :
    clampedGhostResidual dx W E = 0 ↔ E = W := by
  unfold clampedGhostResidual
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact sub_eq_zero.mp h
    · exact absurd h (mul_ne_zero two_ne_zero hdx)
  · intro h
    left
    exact sub_eq_zero.mpr h

/-- Along the western clamped edge `i = 0`, the scaled horizontal centered difference equals
`clampedGhostResidual`. -/
theorem gridAvgDiffX_div_eq_clampedGhostResidual (dx : ℝ) (u : ℤ × ℤ → ℝ) (j : ℤ) :
    NumericalAnalysis.gridAvgDiffX u (0, j) / dx =
      clampedGhostResidual dx (u (-1, j)) (u (1, j)) := by
  simp only [NumericalAnalysis.gridAvgDiffX_apply, clampedGhostResidual, div_eq_mul_inv, mul_inv]
  linarith

end ClampedEdge

/-! ### 4. First-Row Free Edge Ghost Points -/

section FreeEdgeFirstRow

/-- Discrete bending-moment residual `ν (W - 2 O + E) / dx^2 + (N - 2 O + S) / dy^2 - g` along a
horizontal (`y`-normal) free boundary. -/
def freeEdgeMomentResidualNS (ν dx dy O W E N S g : ℝ) : ℝ :=
  ν * (W - 2 * O + E) / dx ^ 2 + (N - 2 * O + S) / dy ^ 2 - g

theorem freeEdgeMomentResidualNS_def (ν dx dy O W E N S g : ℝ) :
    freeEdgeMomentResidualNS ν dx dy O W E N S g =
      ν * (W - 2 * O + E) / dx ^ 2 + (N - 2 * O + S) / dy ^ 2 - g := rfl

/-- First-row ghost-node value `S` along the southern free edge solving the discrete bending-moment
condition with forcing `g`. -/
def freeEdgeFirstGhostS (ν dx dy O W E N g : ℝ) : ℝ :=
  -ν * (W - 2 * O + E) * dy ^ 2 / dx ^ 2 - N + 2 * O + g * dy ^ 2

theorem freeEdgeFirstGhostS_def (ν dx dy O W E N g : ℝ) :
    freeEdgeFirstGhostS ν dx dy O W E N g =
      -ν * (W - 2 * O + E) * dy ^ 2 / dx ^ 2 - N + 2 * O + g * dy ^ 2 := rfl

/-- First-row ghost-node value `N` along the northern free edge solving the discrete bending-moment
condition with forcing `g`. -/
def freeEdgeFirstGhostN (ν dx dy O W E S g : ℝ) : ℝ :=
  -ν * (W - 2 * O + E) * dy ^ 2 / dx ^ 2 - S + 2 * O + g * dy ^ 2

theorem freeEdgeFirstGhostN_def (ν dx dy O W E S g : ℝ) :
    freeEdgeFirstGhostN ν dx dy O W E S g =
      -ν * (W - 2 * O + E) * dy ^ 2 / dx ^ 2 - S + 2 * O + g * dy ^ 2 := rfl

/-- Equivalence between vanishing of the southern discrete bending-moment residual and the
first-row ghost formula `freeEdgeFirstGhostS`. -/
theorem freeEdgeMomentResidualNS_eq_zero_iff_S {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ν O W E N S g : ℝ) :
    freeEdgeMomentResidualNS ν dx dy O W E N S g = 0 ↔
      S = freeEdgeFirstGhostS ν dx dy O W E N g := by
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  have hdy2 : dy ^ 2 ≠ 0 := pow_ne_zero 2 hdy
  unfold freeEdgeMomentResidualNS freeEdgeFirstGhostS
  constructor
  · intro h
    have hmul : (ν * (W - 2 * O + E) / dx ^ 2 + (N - 2 * O + S) / dy ^ 2 - g) *
        (dx ^ 2 * dy ^ 2) = 0 := by rw [h, zero_mul]
    have hlin : ν * (W - 2 * O + E) * dy ^ 2 + (N - 2 * O + S) * dx ^ 2 -
        g * (dx ^ 2 * dy ^ 2) = 0 := by
      calc ν * (W - 2 * O + E) * dy ^ 2 + (N - 2 * O + S) * dx ^ 2 - g * (dx ^ 2 * dy ^ 2)
          = (ν * (W - 2 * O + E) / dx ^ 2 + (N - 2 * O + S) / dy ^ 2 - g) *
              (dx ^ 2 * dy ^ 2) := by field_simp [hdx2, hdy2]
        _ = 0 := hmul
    apply mul_right_cancel₀ hdx2
    calc S * dx ^ 2
        = (-ν * (W - 2 * O + E) * dy ^ 2 - N * dx ^ 2 + 2 * O * dx ^ 2 +
            g * (dx ^ 2 * dy ^ 2)) := by linarith
      _ = (-ν * (W - 2 * O + E) * dy ^ 2 / dx ^ 2 - N + 2 * O + g * dy ^ 2) * dx ^ 2 := by
          field_simp [hdx2]
  · intro h
    rw [h]
    field_simp [hdx2, hdy2]
    ring

/-- Equivalence between vanishing of the northern discrete bending-moment residual and the
first-row ghost formula `freeEdgeFirstGhostN`. -/
theorem freeEdgeMomentResidualNS_eq_zero_iff_N {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ν O W E N S g : ℝ) :
    freeEdgeMomentResidualNS ν dx dy O W E N S g = 0 ↔
      N = freeEdgeFirstGhostN ν dx dy O W E S g := by
  have hswap : freeEdgeMomentResidualNS ν dx dy O W E N S g =
      freeEdgeMomentResidualNS ν dx dy O W E S N g := by
    unfold freeEdgeMomentResidualNS; ring
  rw [hswap, freeEdgeMomentResidualNS_eq_zero_iff_S hdx hdy]
  rfl

/-- Discrete bending-moment residual `(W - 2 O + E) / dx^2 + ν (N - 2 O + S) / dy^2 - g` along the
eastern (`x`-normal) free boundary. -/
def freeEdgeMomentResidualE (ν dx dy O W E N S g : ℝ) : ℝ :=
  (W - 2 * O + E) / dx ^ 2 + ν * (N - 2 * O + S) / dy ^ 2 - g

theorem freeEdgeMomentResidualE_def (ν dx dy O W E N S g : ℝ) :
    freeEdgeMomentResidualE ν dx dy O W E N S g =
      (W - 2 * O + E) / dx ^ 2 + ν * (N - 2 * O + S) / dy ^ 2 - g := rfl

/-- First-row ghost-node value `E` along the eastern free edge solving the discrete bending-moment
condition with forcing `g`. -/
def freeEdgeFirstGhostE (ν dx dy O W N S g : ℝ) : ℝ :=
  -ν * (N - 2 * O + S) * dx ^ 2 / dy ^ 2 - W + 2 * O + g * dx ^ 2

theorem freeEdgeFirstGhostE_def (ν dx dy O W N S g : ℝ) :
    freeEdgeFirstGhostE ν dx dy O W N S g =
      -ν * (N - 2 * O + S) * dx ^ 2 / dy ^ 2 - W + 2 * O + g * dx ^ 2 := rfl

/-- Equivalence between vanishing of the eastern discrete bending-moment residual and the
first-row ghost formula `freeEdgeFirstGhostE`. -/
theorem freeEdgeMomentResidualE_eq_zero_iff_E {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ν O W E N S g : ℝ) :
    freeEdgeMomentResidualE ν dx dy O W E N S g = 0 ↔
      E = freeEdgeFirstGhostE ν dx dy O W N S g := by
  have hrot : freeEdgeMomentResidualE ν dx dy O W E N S g =
      freeEdgeMomentResidualNS ν dy dx O S N W E g := by
    unfold freeEdgeMomentResidualE freeEdgeMomentResidualNS; ring
  rw [hrot, freeEdgeMomentResidualNS_eq_zero_iff_S hdy hdx]
  unfold freeEdgeFirstGhostS freeEdgeFirstGhostE
  have hsym : (-ν * (S - 2 * O + N) * dx ^ 2) / dy ^ 2 =
      (-ν * (N - 2 * O + S) * dx ^ 2) / dy ^ 2 := by ring
  rw [hsym]

/-- Unscaled first-row southern ghost-node expression printed in the source preprint with `+ g`
instead of `+ g * dy ^ 2`. -/
def paperFreeEdgeFirstGhostS (ν dx dy O W E N g : ℝ) : ℝ :=
  -ν * (W - 2 * O + E) * dy ^ 2 / dx ^ 2 - N + 2 * O + g

/-- Exact difference `g * (dy ^ 2 - 1)` between the true first-row southern ghost value and the
unscaled source preprint display. -/
theorem freeEdgeFirstGhostS_sub_paper (ν dx dy O W E N g : ℝ) :
    freeEdgeFirstGhostS ν dx dy O W E N g - paperFreeEdgeFirstGhostS ν dx dy O W E N g =
      g * (dy ^ 2 - 1) := by
  unfold freeEdgeFirstGhostS paperFreeEdgeFirstGhostS
  ring

/-- Whenever `g ≠ 0` and `dy ^ 2 ≠ 1`, the unscaled source preprint expression differs strictly
from the true first-row southern ghost value. -/
theorem freeEdgeFirstGhostS_ne_paper {g dy : ℝ} (hg : g ≠ 0) (hdy : dy ^ 2 ≠ 1)
    (ν dx O W E N : ℝ) :
    freeEdgeFirstGhostS ν dx dy O W E N g ≠ paperFreeEdgeFirstGhostS ν dx dy O W E N g := by
  intro h
  have hsub : g * (dy ^ 2 - 1) = 0 := by
    rw [← freeEdgeFirstGhostS_sub_paper ν dx dy O W E N g, h, sub_self]
  rcases mul_eq_zero.mp hsub with hg0 | hdy1
  · exact hg hg0
  · exact hdy (sub_eq_zero.mp hdy1)

end FreeEdgeFirstRow

/-! ### 5. Second-Row Free Edge Ghost Points -/

section FreeEdgeSecondRow

/-- Discrete Kelvin-Kirchhoff shear residual along a horizontal (`y`-normal) free boundary. -/
def freeEdgeShearResidualNS (ν dx dy N NN S SS NE NW SE SW h : ℝ) : ℝ :=
  (SS - 2 * S + 2 * N - NN) / (2 * dy ^ 3) +
    (2 - ν) * (SE - NE - 2 * S + 2 * N + SW - NW) / (2 * dx ^ 2 * dy) - h

theorem freeEdgeShearResidualNS_def (ν dx dy N NN S SS NE NW SE SW h : ℝ) :
    freeEdgeShearResidualNS ν dx dy N NN S SS NE NW SE SW h =
      (SS - 2 * S + 2 * N - NN) / (2 * dy ^ 3) +
        (2 - ν) * (SE - NE - 2 * S + 2 * N + SW - NW) / (2 * dx ^ 2 * dy) - h := rfl

/-- Second-row ghost-node value `SS` along the southern free edge solving the discrete shear
condition with forcing `h`. -/
def freeEdgeSecondGhostSS (ν dx dy N NN S NE NW SE SW h : ℝ) : ℝ :=
  -(2 - ν) * dy ^ 2 * (SE - NE - 2 * S + 2 * N + SW - NW) / dx ^ 2 +
    2 * S - 2 * N + NN + 2 * dy ^ 3 * h

theorem freeEdgeSecondGhostSS_def (ν dx dy N NN S NE NW SE SW h : ℝ) :
    freeEdgeSecondGhostSS ν dx dy N NN S NE NW SE SW h =
      -(2 - ν) * dy ^ 2 * (SE - NE - 2 * S + 2 * N + SW - NW) / dx ^ 2 +
        2 * S - 2 * N + NN + 2 * dy ^ 3 * h := rfl

/-- Second-row ghost-node value `NN` along the northern free edge solving the discrete shear
condition with forcing `h`. -/
def freeEdgeSecondGhostNN (ν dx dy N S SS NE NW SE SW h : ℝ) : ℝ :=
  (2 - ν) * dy ^ 2 * (SE - NE - 2 * S + 2 * N + SW - NW) / dx ^ 2 +
    SS - 2 * S + 2 * N - 2 * dy ^ 3 * h

theorem freeEdgeSecondGhostNN_def (ν dx dy N S SS NE NW SE SW h : ℝ) :
    freeEdgeSecondGhostNN ν dx dy N S SS NE NW SE SW h =
      (2 - ν) * dy ^ 2 * (SE - NE - 2 * S + 2 * N + SW - NW) / dx ^ 2 +
        SS - 2 * S + 2 * N - 2 * dy ^ 3 * h := rfl

/-- Equivalence between vanishing of the horizontal discrete shear residual and the second-row
southern ghost formula `freeEdgeSecondGhostSS`. -/
theorem freeEdgeShearResidualNS_eq_zero_iff_SS {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ν N NN S SS NE NW SE SW h : ℝ) :
    freeEdgeShearResidualNS ν dx dy N NN S SS NE NW SE SW h = 0 ↔
      SS = freeEdgeSecondGhostSS ν dx dy N NN S NE NW SE SW h := by
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  have hdy3 : dy ^ 3 ≠ 0 := pow_ne_zero 3 hdy
  have hden1 : 2 * dy ^ 3 ≠ 0 := mul_ne_zero two_ne_zero hdy3
  have hden2 : 2 * dx ^ 2 * dy ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hdx2) hdy
  unfold freeEdgeShearResidualNS freeEdgeSecondGhostSS
  constructor
  · intro hres
    have hmul : ((SS - 2 * S + 2 * N - NN) / (2 * dy ^ 3) +
        (2 - ν) * (SE - NE - 2 * S + 2 * N + SW - NW) / (2 * dx ^ 2 * dy) - h) *
        (2 * dx ^ 2 * dy ^ 3) = 0 := by rw [hres, zero_mul]
    have hlin : (SS - 2 * S + 2 * N - NN) * dx ^ 2 +
        (2 - ν) * (SE - NE - 2 * S + 2 * N + SW - NW) * dy ^ 2 -
        h * (2 * dx ^ 2 * dy ^ 3) = 0 := by
      calc (SS - 2 * S + 2 * N - NN) * dx ^ 2 +
            (2 - ν) * (SE - NE - 2 * S + 2 * N + SW - NW) * dy ^ 2 -
            h * (2 * dx ^ 2 * dy ^ 3)
          = ((SS - 2 * S + 2 * N - NN) / (2 * dy ^ 3) +
              (2 - ν) * (SE - NE - 2 * S + 2 * N + SW - NW) / (2 * dx ^ 2 * dy) - h) *
              (2 * dx ^ 2 * dy ^ 3) := by field_simp [hden1, hden2]
        _ = 0 := hmul
    apply mul_right_cancel₀ hdx2
    calc SS * dx ^ 2
        = (-(2 - ν) * dy ^ 2 * (SE - NE - 2 * S + 2 * N + SW - NW) +
            (2 * S - 2 * N + NN + 2 * dy ^ 3 * h) * dx ^ 2) := by linarith
      _ = (-(2 - ν) * dy ^ 2 * (SE - NE - 2 * S + 2 * N + SW - NW) / dx ^ 2 +
            2 * S - 2 * N + NN + 2 * dy ^ 3 * h) * dx ^ 2 := by field_simp [hdx2]; ring
  · intro hSS
    rw [hSS]
    field_simp [hdx2, hden1, hden2]
    ring

/-- Equivalence between vanishing of the horizontal discrete shear residual and the second-row
northern ghost formula `freeEdgeSecondGhostNN`. -/
theorem freeEdgeShearResidualNS_eq_zero_iff_NN {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ν N NN S SS NE NW SE SW h : ℝ) :
    freeEdgeShearResidualNS ν dx dy N NN S SS NE NW SE SW h = 0 ↔
      NN = freeEdgeSecondGhostNN ν dx dy N S SS NE NW SE SW h := by
  rw [freeEdgeShearResidualNS_eq_zero_iff_SS hdx hdy]
  unfold freeEdgeSecondGhostSS freeEdgeSecondGhostNN
  have hneg : -(2 - ν) * dy ^ 2 * (SE - NE - 2 * S + 2 * N + SW - NW) / dx ^ 2 =
      -((2 - ν) * dy ^ 2 * (SE - NE - 2 * S + 2 * N + SW - NW) / dx ^ 2) := by ring
  rw [hneg]
  constructor <;> intro h <;> linarith

/-- Discrete Kelvin-Kirchhoff shear residual along the eastern (`x`-normal) free boundary. -/
def freeEdgeShearResidualE (ν dx dy E EE W WW NE NW SE SW h : ℝ) : ℝ :=
  (EE - 2 * E + 2 * W - WW) / (2 * dx ^ 3) +
    (2 - ν) * (SE - SW - 2 * E + 2 * W + NE - NW) / (2 * dy ^ 2 * dx) - h

theorem freeEdgeShearResidualE_def (ν dx dy E EE W WW NE NW SE SW h : ℝ) :
    freeEdgeShearResidualE ν dx dy E EE W WW NE NW SE SW h =
      (EE - 2 * E + 2 * W - WW) / (2 * dx ^ 3) +
        (2 - ν) * (SE - SW - 2 * E + 2 * W + NE - NW) / (2 * dy ^ 2 * dx) - h := rfl

/-- Second-row ghost-node value `EE` along the eastern free edge solving the discrete shear
condition with forcing `h`. -/
def freeEdgeSecondGhostEE (ν dx dy E W WW NE NW SE SW h : ℝ) : ℝ :=
  -(2 - ν) * dx ^ 2 * (SE - SW - 2 * E + 2 * W + NE - NW) / dy ^ 2 +
    2 * E - 2 * W + WW + 2 * dx ^ 3 * h

theorem freeEdgeSecondGhostEE_def (ν dx dy E W WW NE NW SE SW h : ℝ) :
    freeEdgeSecondGhostEE ν dx dy E W WW NE NW SE SW h =
      -(2 - ν) * dx ^ 2 * (SE - SW - 2 * E + 2 * W + NE - NW) / dy ^ 2 +
        2 * E - 2 * W + WW + 2 * dx ^ 3 * h := rfl

/-- Equivalence between vanishing of the eastern discrete shear residual and the second-row
eastern ghost formula `freeEdgeSecondGhostEE`. -/
theorem freeEdgeShearResidualE_eq_zero_iff_EE {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (ν E EE W WW NE NW SE SW h : ℝ) :
    freeEdgeShearResidualE ν dx dy E EE W WW NE NW SE SW h = 0 ↔
      EE = freeEdgeSecondGhostEE ν dx dy E W WW NE NW SE SW h := by
  have hrot : freeEdgeShearResidualE ν dx dy E EE W WW NE NW SE SW h =
      freeEdgeShearResidualNS ν dy dx W WW E EE SW NW SE NE h := by
    unfold freeEdgeShearResidualE freeEdgeShearResidualNS; ring
  rw [hrot, freeEdgeShearResidualNS_eq_zero_iff_SS hdy hdx]
  rfl

/-- Unscaled second-row southern ghost-node expression printed in the source preprint with `+ h`
instead of `+ 2 * dy ^ 3 * h`. -/
def paperFreeEdgeSecondGhostSS (ν dx dy N NN S NE NW SE SW h : ℝ) : ℝ :=
  -(2 - ν) * dy ^ 2 * (SE - NE - 2 * S + 2 * N + SW - NW) / dx ^ 2 +
    2 * S - 2 * N + NN + h

/-- Exact difference `h * (2 * dy ^ 3 - 1)` between the true second-row southern ghost value and
the unscaled source preprint display. -/
theorem freeEdgeSecondGhostSS_sub_paper (ν dx dy N NN S NE NW SE SW h : ℝ) :
    freeEdgeSecondGhostSS ν dx dy N NN S NE NW SE SW h -
      paperFreeEdgeSecondGhostSS ν dx dy N NN S NE NW SE SW h =
      h * (2 * dy ^ 3 - 1) := by
  unfold freeEdgeSecondGhostSS paperFreeEdgeSecondGhostSS
  ring

/-- Whenever `h ≠ 0` and `2 * dy ^ 3 ≠ 1`, the unscaled source preprint expression differs strictly
from the true second-row southern ghost value. -/
theorem freeEdgeSecondGhostSS_ne_paper {h dy : ℝ} (hh : h ≠ 0) (hdy : 2 * dy ^ 3 ≠ 1)
    (ν dx N NN S NE NW SE SW : ℝ) :
    freeEdgeSecondGhostSS ν dx dy N NN S NE NW SE SW h ≠
      paperFreeEdgeSecondGhostSS ν dx dy N NN S NE NW SE SW h := by
  intro heq
  have hsub : h * (2 * dy ^ 3 - 1) = 0 := by
    rw [← freeEdgeSecondGhostSS_sub_paper ν dx dy N NN S NE NW SE SW h, heq, sub_self]
  rcases mul_eq_zero.mp hsub with hh0 | hdy1
  · exact hh hh0
  · exact hdy (sub_eq_zero.mp hdy1)

end FreeEdgeSecondRow

end Papers.arxiv_2110_03503
