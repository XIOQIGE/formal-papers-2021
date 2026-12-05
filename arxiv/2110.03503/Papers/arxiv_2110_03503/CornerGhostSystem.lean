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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Free-Free Corner Ghost-Node Linear Systems and Closed-Form Solutions

This module formalizes the finite difference ghost-node calculation at the free-free corners of
a rectangular Kirchhoff-Love plate (`arXiv:2110.03503`). At the north-east free-free corner
between $\Gamma_N$ and $\Gamma_E$, seven coupled linear equations determine the seven outer
ghost-point displacements $(E, N, NE, EE, NN, NNW, SEE)$ in terms of twelve surrounding interior
and edge-row nodal values and constant moment and shear boundary loads $(G, H)$.

## Main declarations

- `CornerKnownNodes`, `CornerGhostNodes`, `CornerLoad`: Cardinal stencil nodal data, the seven
  unknown ghost displacements, and constant moment/shear edge loads with additive/scaling
  structure for superposition.
- `IsCornerGhostSolution`: The 7-equation finite difference corner boundary system.
- `cornerSystemMatrix`, `cornerSystemRhs`, `isCornerGhostSolution_iff_mulVec`: Explicit
  $7 \times 7$ linear system equivalence $M x = b$.
- `det_cornerSystemMatrix`, `det_cornerSystemMatrix_ne_zero`: Closed-form determinant
  $\det M = (1 - \nu^2) / (16\,dx^8\,dy^8)$ and non-singularity for $\nu \in (0, 1/2)$ and
  $dx, dy \neq 0$.
- `solveCornerGhost`, `isCornerGhostSolution_iff_eq_solveCornerGhost`: Exact closed-form solver
  and uniqueness theorem, together with specializations `solveCornerGhost_zero_eq`,
  `solveCornerGhost_pureMoment_eq`, `solveCornerGhost_pureShear_eq`, and
  `solveCornerGhost_superposition`.
- `SECornerKnownNodes`, `SECornerGhostNodes`, `IsSECornerGhostSolution`,
  `isSECornerGhostSolution_iff_reflect`: Reflection symmetry mapping the $\Gamma_S$–$\Gamma_E$
  free-free corner system onto the $\Gamma_N$–$\Gamma_E$ system.
- `paperReportedSEE0`, `paperReportedNNH`, `paperReportedNNWH`,
  `not_isCornerGhostSolution_paperReportedSEE0`, `not_isCornerGhostSolution_paperReportedNNH`,
  `not_isCornerGhostSolution_paperReportedNNWH`: Explicit counterexamples documenting typographical
  errors in the source paper's printed closed-form expressions.

## Source correspondence

- Section 2.2.3 (`Corners`, `main.tex:242-279`, equation `` and `fig:nodeorder`):
  modeled by `CornerKnownNodes`, `CornerGhostNodes`, `IsCornerGhostSolution` with
  `CornerLoad.zero`, `solveCornerGhost_zero_eq`, and `isSECornerGhostSolution_iff_reflect`.
- Section 3 (`Non-zero Edge Conditions`, `main.tex:280-353`, equations `` and
  ``): modeled by `CornerLoad`, `solveCornerGhost_pureMoment_eq`,
  `solveCornerGhost_pureShear_eq`, and `solveCornerGhost_superposition`.

## Formalization Notes

- In `main.tex:274` (repeated in `main.tex:319` and `main.tex:351`), the homogeneous part of $SEE$
  is printed as
  `((ν - 2) * (2*O - W - 2*SE + 2*SW + 2*SSE - SSW) * dy^2) / dx^2 + (2*SWW + 2*SE - 2*SW)`,
  with `- W`, `+ 2*SSE`, inverted grid ratio `dy^2 / dx^2`, and `2*SWW` in place of `- 2*W`,
  `+ SSE`, `dx^2 / dy^2`, and `SWW`. Disproved in `not_isCornerGhostSolution_paperReportedSEE0`.
- In `main.tex:349` and `main.tex:350`, the pure-shear formulas for $NN$ and $NNW$ end with
  `- 2 * H * dx^3` instead of `- 2 * H * dy^3`. Disproved in
  `not_isCornerGhostSolution_paperReportedNNH` and `not_isCornerGhostSolution_paperReportedNNWH`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_03503

open scoped Matrix

/-! ### Stencil Nodal Data Structures and Edge Loads -/

/-- Known nodal displacements at the twelve interior and first-row edge points surrounding the
north-east free-free corner $O$. -/
@[ext]
structure CornerKnownNodes where
  /-- Displacement at the corner node $O$. -/
  O : ℝ
  /-- Displacement one step west of $O$ along $\Gamma_N$. -/
  W : ℝ
  /-- Displacement two steps west of $O$ along $\Gamma_N$. -/
  WW : ℝ
  /-- Displacement one step south of $O$ along $\Gamma_E$. -/
  S : ℝ
  /-- Displacement two steps south of $O$ along $\Gamma_E$. -/
  SS : ℝ
  /-- Interior displacement one step south-west of $O$. -/
  SW : ℝ
  /-- First-row ghost displacement north-west of $O$ above $\Gamma_N$. -/
  NW : ℝ
  /-- First-row ghost displacement south-east of $O$ right of $\Gamma_E$. -/
  SE : ℝ
  /-- Interior displacement two steps south and one step west of $O$. -/
  SSW : ℝ
  /-- Interior displacement one step south and two steps west of $O$. -/
  SWW : ℝ
  /-- First-row ghost displacement one step north and two steps west of $O$. -/
  NWW : ℝ
  /-- First-row ghost displacement two steps south and one step east of $O$. -/
  SSE : ℝ

instance : Zero CornerKnownNodes where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Pointwise addition of known nodal stencil values. -/
def CornerKnownNodes.add (a b : CornerKnownNodes) : CornerKnownNodes where
  O := a.O + b.O
  W := a.W + b.W
  WW := a.WW + b.WW
  S := a.S + b.S
  SS := a.SS + b.SS
  SW := a.SW + b.SW
  NW := a.NW + b.NW
  SE := a.SE + b.SE
  SSW := a.SSW + b.SSW
  SWW := a.SWW + b.SWW
  NWW := a.NWW + b.NWW
  SSE := a.SSE + b.SSE

instance : Add CornerKnownNodes where
  add := CornerKnownNodes.add

@[simp] theorem CornerKnownNodes.add_eq (a b : CornerKnownNodes) :
    a + b = CornerKnownNodes.add a b := rfl

instance : SMul ℝ CornerKnownNodes where
  smul c a :=
    { O := c * a.O, W := c * a.W, WW := c * a.WW, S := c * a.S, SS := c * a.SS
      SW := c * a.SW, NW := c * a.NW, SE := c * a.SE, SSW := c * a.SSW
      SWW := c * a.SWW, NWW := c * a.NWW, SSE := c * a.SSE }

/-- The seven unknown ghost-point displacements surrounding the north-east free-free corner $O$. -/
@[ext]
structure CornerGhostNodes where
  /-- Ghost displacement one step east of $O$. -/
  E : ℝ
  /-- Ghost displacement one step north of $O$. -/
  N : ℝ
  /-- Ghost displacement north-east of $O$. -/
  NE : ℝ
  /-- Ghost displacement two steps east of $O$. -/
  EE : ℝ
  /-- Ghost displacement two steps north of $O$. -/
  NN : ℝ
  /-- Ghost displacement two steps north and one step west of $O$. -/
  NNW : ℝ
  /-- Ghost displacement one step south and two steps east of $O$. -/
  SEE : ℝ

instance : Zero CornerGhostNodes where
  zero := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Pointwise addition of corner ghost-node displacements. -/
def CornerGhostNodes.add (a b : CornerGhostNodes) : CornerGhostNodes where
  E := a.E + b.E
  N := a.N + b.N
  NE := a.NE + b.NE
  EE := a.EE + b.EE
  NN := a.NN + b.NN
  NNW := a.NNW + b.NNW
  SEE := a.SEE + b.SEE

instance : Add CornerGhostNodes where
  add := CornerGhostNodes.add

@[simp] theorem CornerGhostNodes.add_eq (a b : CornerGhostNodes) :
    a + b = CornerGhostNodes.add a b := rfl

instance : SMul ℝ CornerGhostNodes where
  smul c a :=
    { E := c * a.E, N := c * a.N, NE := c * a.NE, EE := c * a.EE
      NN := c * a.NN, NNW := c * a.NNW, SEE := c * a.SEE }

/-- Converts a 7-tuple of corner ghost displacements into a coordinate vector in `Fin 7 → ℝ`
ordered as `(E, N, NE, EE, NN, NNW, SEE)`. -/
def CornerGhostNodes.toVec (g : CornerGhostNodes) : Fin 7 → ℝ
  | 0 => g.E
  | 1 => g.N
  | 2 => g.NE
  | 3 => g.EE
  | 4 => g.NN
  | 5 => g.NNW
  | 6 => g.SEE

/-- Constructs `CornerGhostNodes` from a coordinate vector in `Fin 7 → ℝ`. -/
def CornerGhostNodes.ofVec (v : Fin 7 → ℝ) : CornerGhostNodes :=
  ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩

/-- Left-inverse property of `CornerGhostNodes.ofVec` on `CornerGhostNodes.toVec`. -/
@[simp]
theorem CornerGhostNodes.ofVec_toVec (g : CornerGhostNodes) :
    CornerGhostNodes.ofVec g.toVec = g := by
  ext <;> rfl

/-- Right-inverse property of `CornerGhostNodes.toVec` on `CornerGhostNodes.ofVec`. -/
@[simp]
theorem CornerGhostNodes.toVec_ofVec (v : Fin 7 → ℝ) :
    (CornerGhostNodes.ofVec v).toVec = v := by
  funext i
  fin_cases i <;> rfl

/-- Injectivity of `CornerGhostNodes.toVec`. -/
theorem CornerGhostNodes.toVec_inj {g₁ g₂ : CornerGhostNodes} (h : g₁.toVec = g₂.toVec) :
    g₁ = g₂ := by
  have h' := congrArg CornerGhostNodes.ofVec h
  simpa using h'

/-- Constant moment load $G$ and shear load $H$ applied on the free edges meeting at a corner. -/
@[ext]
structure CornerLoad where
  /-- Constant edge bending moment $G$. -/
  G : ℝ
  /-- Constant edge transverse shear $H$. -/
  H : ℝ

instance : Zero CornerLoad where
  zero := ⟨0, 0⟩

instance : Add CornerLoad where
  add a b := ⟨a.G + b.G, a.H + b.H⟩

instance : SMul ℝ CornerLoad where
  smul c a := ⟨c * a.G, c * a.H⟩

/-- Zero edge loading $(G, H) = (0, 0)$. -/
def CornerLoad.zero : CornerLoad := ⟨0, 0⟩

/-- Pure constant bending moment load $(G, H) = (G, 0)$. -/
def CornerLoad.pureMoment (G : ℝ) : CornerLoad := ⟨G, 0⟩

/-- Pure constant transverse shear load $(G, H) = (0, H)$. -/
def CornerLoad.pureShear (H : ℝ) : CornerLoad := ⟨0, H⟩

/-- Decomposition of an arbitrary constant load into pure moment plus pure shear. -/
theorem CornerLoad.pureMoment_add_pureShear (G H : ℝ) :
    CornerLoad.pureMoment G + CornerLoad.pureShear H = ⟨G, H⟩ := by
  ext
  · change G + 0 = G; exact add_zero G
  · change 0 + H = H; exact zero_add H

/-! ### The 7-Equation Corner Linear System -/

/-- Predicate expressing that `ghost` solves the coupled 7-equation finite difference boundary
system at the north-east free-free corner for Poisson ratio `ν`, mesh spacings `dx`, `dy`,
known nodal values `known`, and constant edge loads `load`. -/
def IsCornerGhostSolution (ν dx dy : ℝ) (known : CornerKnownNodes) (load : CornerLoad)
    (ghost : CornerGhostNodes) : Prop :=
  ν * (known.W - 2 * known.O + ghost.E) / dx ^ 2 +
      (ghost.N - 2 * known.O + known.S) / dy ^ 2 = load.G ∧
  (known.W - 2 * known.O + ghost.E) / dx ^ 2 +
      ν * (ghost.N - 2 * known.O + known.S) / dy ^ 2 = load.G ∧
  (known.SS - 2 * known.S + 2 * ghost.N - ghost.NN) / (2 * dy ^ 3) +
      (2 - ν) * (known.SE - ghost.NE - 2 * known.S + 2 * ghost.N + known.SW - known.NW) /
        (2 * dx ^ 2 * dy) = load.H ∧
  (known.SSW - 2 * known.SW + 2 * known.NW - ghost.NNW) / (2 * dy ^ 3) +
      (2 - ν) * (known.S - ghost.N - 2 * known.SW + 2 * known.NW + known.SWW - known.NWW) /
        (2 * dx ^ 2 * dy) = load.H ∧
  (ghost.EE - 2 * ghost.E + 2 * known.W - known.WW) / (2 * dx ^ 3) +
      (2 - ν) * (known.SE - known.SW - 2 * ghost.E + 2 * known.W + ghost.NE - known.NW) /
        (2 * dy ^ 2 * dx) = load.H ∧
  (ghost.SEE - 2 * known.SE + 2 * known.SW - known.SWW) / (2 * dx ^ 3) +
      (2 - ν) * (known.SSE - known.SSW - 2 * known.SE + 2 * known.SW + ghost.E - known.W) /
        (2 * dy ^ 2 * dx) = load.H ∧
  known.SE - ghost.NE - known.SW + known.NW = 0

/-- Explicit $7 \times 7$ coefficient matrix for the north-east corner ghost-node linear system
ordered by `(E, N, NE, EE, NN, NNW, SEE)`. -/
def cornerSystemMatrix (ν dx dy : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => ν / dx ^ 2
    | 0, 1 => 1 / dy ^ 2
    | 1, 0 => 1 / dx ^ 2
    | 1, 1 => ν / dy ^ 2
    | 2, 1 => 2 / (2 * dy ^ 3) + (2 - ν) * 2 / (2 * dx ^ 2 * dy)
    | 2, 2 => -(2 - ν) / (2 * dx ^ 2 * dy)
    | 2, 4 => -1 / (2 * dy ^ 3)
    | 3, 1 => -(2 - ν) / (2 * dx ^ 2 * dy)
    | 3, 5 => -1 / (2 * dy ^ 3)
    | 4, 0 => -2 / (2 * dx ^ 3) + (2 - ν) * (-2) / (2 * dy ^ 2 * dx)
    | 4, 2 => (2 - ν) / (2 * dy ^ 2 * dx)
    | 4, 3 => 1 / (2 * dx ^ 3)
    | 5, 0 => (2 - ν) / (2 * dy ^ 2 * dx)
    | 5, 6 => 1 / (2 * dx ^ 3)
    | 6, 2 => -1
    | _, _ => 0

/-- Right-hand side vector in `Fin 7 → ℝ` for the north-east corner ghost-node linear system. -/
def cornerSystemRhs (ν dx dy : ℝ) (known : CornerKnownNodes) (load : CornerLoad) : Fin 7 → ℝ
  | 0 => load.G - ν * (known.W - 2 * known.O) / dx ^ 2 - (-2 * known.O + known.S) / dy ^ 2
  | 1 => load.G - (known.W - 2 * known.O) / dx ^ 2 - ν * (-2 * known.O + known.S) / dy ^ 2
  | 2 => load.H - (known.SS - 2 * known.S) / (2 * dy ^ 3) -
      (2 - ν) * (known.SE - 2 * known.S + known.SW - known.NW) / (2 * dx ^ 2 * dy)
  | 3 => load.H - (known.SSW - 2 * known.SW + 2 * known.NW) / (2 * dy ^ 3) -
      (2 - ν) * (known.S - 2 * known.SW + 2 * known.NW + known.SWW - known.NWW) / (2 * dx ^ 2 * dy)
  | 4 => load.H - (2 * known.W - known.WW) / (2 * dx ^ 3) -
      (2 - ν) * (known.SE - known.SW + 2 * known.W - known.NW) / (2 * dy ^ 2 * dx)
  | 5 => load.H - (-2 * known.SE + 2 * known.SW - known.SWW) / (2 * dx ^ 3) -
      (2 - ν) * (known.SSE - known.SSW - 2 * known.SE + 2 * known.SW - known.W) / (2 * dy ^ 2 * dx)
  | 6 => -(known.SE - known.SW + known.NW)

/-- Equivalence between `IsCornerGhostSolution` and the matrix equation
`cornerSystemMatrix ν dx dy *ᵥ ghost.toVec = cornerSystemRhs ν dx dy known load`. -/
theorem isCornerGhostSolution_iff_mulVec (ν dx dy : ℝ) (known : CornerKnownNodes)
    (load : CornerLoad) (ghost : CornerGhostNodes) :
    IsCornerGhostSolution ν dx dy known load ghost ↔
      cornerSystemMatrix ν dx dy *ᵥ ghost.toVec = cornerSystemRhs ν dx dy known load := by
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [IsCornerGhostSolution, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Fin.sum_univ_zero, cornerSystemMatrix, cornerSystemRhs, CornerGhostNodes.toVec,
    Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc,
    add_zero, IsEmpty.forall_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
    · linear_combination h5
    · linear_combination h6
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, -⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination h0
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
    · linear_combination h5
    · linear_combination h6

/-- Closed-form determinant of the $7 \times 7$ corner ghost-node coefficient matrix. -/
theorem det_cornerSystemMatrix (ν dx dy : ℝ) :
    (cornerSystemMatrix ν dx dy).det = (1 - ν ^ 2) / (16 * dx ^ 8 * dy ^ 8) := by
  rw [Matrix.det_succ_column _ (Fin.last 6)]
  rw [Finset.sum_eq_single (5 : Fin 7)]
  · rw [Matrix.det_succ_column _ (Fin.last 5)]
    rw [Finset.sum_eq_single (3 : Fin 6)]
    · rw [Matrix.det_succ_column _ (Fin.last 4)]
      rw [Finset.sum_eq_single (2 : Fin 5)]
      · rw [Matrix.det_succ_column _ (Fin.last 3)]
        rw [Finset.sum_eq_single (2 : Fin 4)]
        · rw [Matrix.det_succ_column _ (Fin.last 2)]
          rw [Finset.sum_eq_single (2 : Fin 3)]
          · rw [Matrix.det_fin_two]
            simp only [Matrix.submatrix_apply, cornerSystemMatrix, Matrix.of_apply, Fin.last,
              Fin.succAbove]
            norm_num
            ring
          · intro i _ hi
            fin_cases i <;> simp at hi <;>
              simp [Matrix.submatrix_apply, cornerSystemMatrix, Fin.last, Fin.succAbove]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · intro i _ hi
          fin_cases i <;> simp at hi <;>
            simp [Matrix.submatrix_apply, cornerSystemMatrix, Fin.last, Fin.succAbove]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro i _ hi
        fin_cases i <;> simp at hi <;>
          simp [Matrix.submatrix_apply, cornerSystemMatrix, Fin.last, Fin.succAbove]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro i _ hi
      fin_cases i <;> simp at hi <;>
        simp [Matrix.submatrix_apply, cornerSystemMatrix, Fin.last, Fin.succAbove]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro i _ hi
    fin_cases i <;> simp at hi <;>
      simp [cornerSystemMatrix, Fin.last]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Non-singularity of `cornerSystemMatrix ν dx dy` for physical Poisson ratios $\nu \in (0, 1/2)$
and non-zero grid spacings $dx, dy \neq 0$. -/
theorem det_cornerSystemMatrix_ne_zero {ν dx dy : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) :
    (cornerSystemMatrix ν dx dy).det ≠ 0 := by
  rw [det_cornerSystemMatrix]
  have hnum : 1 - ν ^ 2 ≠ 0 := by nlinarith
  have hden : 16 * dx ^ 8 * dy ^ 8 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 8 hdx)) (pow_ne_zero 8 hdy)
  exact div_ne_zero hnum hden

/-! ### Closed-Form Solver, Uniqueness, and Specializations -/

/-- Closed-form solution for the seven ghost-node displacements at the north-east free-free
corner under constant bending moment $G$ and constant transverse shear $H$. -/
def solveCornerGhost (ν dx dy : ℝ) (known : CornerKnownNodes) (load : CornerLoad) :
    CornerGhostNodes where
  E := 2 * known.O - known.W + load.G * dx ^ 2 / (ν + 1)
  N := 2 * known.O - known.S + load.G * dy ^ 2 / (ν + 1)
  NE := known.SE - known.SW + known.NW
  EE := (-4 * known.O + 4 * known.W + 2 * known.SE - 2 * known.SW) * (ν - 2) * dx ^ 2 / dy ^ 2 +
    (4 * known.O - 4 * known.W + known.WW) -
    (2 * load.G * dx ^ 4 * ν - 4 * load.G * dx ^ 4) / (dy ^ 2 * (ν + 1)) +
    2 * load.G * dx ^ 2 / (ν + 1) + 2 * load.H * dx ^ 3
  NN := (-4 * known.O + 4 * known.S + 2 * known.NW - 2 * known.SW) * (ν - 2) * dy ^ 2 / dx ^ 2 +
    (4 * known.O - 4 * known.S + known.SS) -
    (2 * load.G * dy ^ 4 * ν - 4 * load.G * dy ^ 4) / (dx ^ 2 * (ν + 1)) +
    2 * load.G * dy ^ 2 / (ν + 1) - 2 * load.H * dy ^ 3
  NNW := (ν - 2) * (2 * known.O - known.SWW - 2 * known.S - 2 * known.NW + 2 * known.SW +
    known.NWW) * dy ^ 2 / dx ^ 2 + (2 * known.NW - 2 * known.SW + known.SSW) +
    load.G * (-2 + ν) * dy ^ 4 / (dx ^ 2 * (ν + 1)) - 2 * load.H * dy ^ 3
  SEE := (ν - 2) * (2 * known.O - 2 * known.W - 2 * known.SE + 2 * known.SW + known.SSE -
    known.SSW) * dx ^ 2 / dy ^ 2 + (known.SWW + 2 * known.SE - 2 * known.SW) +
    load.G * (-2 + ν) * dx ^ 4 / (dy ^ 2 * (ν + 1)) + 2 * load.H * dx ^ 3

theorem solveCornerGhost_def (ν dx dy : ℝ) (known : CornerKnownNodes) (load : CornerLoad) :
    solveCornerGhost ν dx dy known load =
      { E := 2 * known.O - known.W + load.G * dx ^ 2 / (ν + 1)
        N := 2 * known.O - known.S + load.G * dy ^ 2 / (ν + 1)
        NE := known.SE - known.SW + known.NW
        EE := (-4 * known.O + 4 * known.W + 2 * known.SE - 2 * known.SW) * (ν - 2) *
          dx ^ 2 / dy ^ 2 + (4 * known.O - 4 * known.W + known.WW) -
          (2 * load.G * dx ^ 4 * ν - 4 * load.G * dx ^ 4) / (dy ^ 2 * (ν + 1)) +
          2 * load.G * dx ^ 2 / (ν + 1) + 2 * load.H * dx ^ 3
        NN := (-4 * known.O + 4 * known.S + 2 * known.NW - 2 * known.SW) * (ν - 2) *
          dy ^ 2 / dx ^ 2 + (4 * known.O - 4 * known.S + known.SS) -
          (2 * load.G * dy ^ 4 * ν - 4 * load.G * dy ^ 4) / (dx ^ 2 * (ν + 1)) +
          2 * load.G * dy ^ 2 / (ν + 1) - 2 * load.H * dy ^ 3
        NNW := (ν - 2) * (2 * known.O - known.SWW - 2 * known.S - 2 * known.NW + 2 * known.SW +
          known.NWW) * dy ^ 2 / dx ^ 2 + (2 * known.NW - 2 * known.SW + known.SSW) +
          load.G * (-2 + ν) * dy ^ 4 / (dx ^ 2 * (ν + 1)) - 2 * load.H * dy ^ 3
        SEE := (ν - 2) * (2 * known.O - 2 * known.W - 2 * known.SE + 2 * known.SW + known.SSE -
          known.SSW) * dx ^ 2 / dy ^ 2 + (known.SWW + 2 * known.SE - 2 * known.SW) +
          load.G * (-2 + ν) * dx ^ 4 / (dy ^ 2 * (ν + 1)) + 2 * load.H * dx ^ 3 } := rfl

/-- Direct verification that `solveCornerGhost` satisfies all seven corner boundary equations. -/
theorem isCornerGhostSolution_solveCornerGhost {ν dx dy : ℝ} (hν0 : 0 < ν) (_hν1 : ν < 1 / 2)
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (known : CornerKnownNodes) (load : CornerLoad) :
    IsCornerGhostSolution ν dx dy known load (solveCornerGhost ν dx dy known load) := by
  have hν : ν + 1 ≠ 0 := by linarith
  dsimp [IsCornerGhostSolution, solveCornerGhost]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · ring

/-- Uniqueness of solutions to the 7-equation corner ghost-node system when $\nu \in (0, 1/2)$
and $dx, dy \neq 0$. -/
theorem isCornerGhostSolution_unique {ν dx dy : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) {known : CornerKnownNodes} {load : CornerLoad}
    {ghost₁ ghost₂ : CornerGhostNodes}
    (h₁ : IsCornerGhostSolution ν dx dy known load ghost₁)
    (h₂ : IsCornerGhostSolution ν dx dy known load ghost₂) :
    ghost₁ = ghost₂ := by
  rw [isCornerGhostSolution_iff_mulVec] at h₁ h₂
  have hdet : IsUnit (cornerSystemMatrix ν dx dy).det :=
    (det_cornerSystemMatrix_ne_zero hν0 hν1 hdx hdy).isUnit
  have hdiff : cornerSystemMatrix ν dx dy *ᵥ (ghost₁.toVec - ghost₂.toVec) = 0 := by
    rw [Matrix.mulVec_sub, h₁, h₂, sub_self]
  have hzero : ghost₁.toVec - ghost₂.toVec = 0 := by
    calc
      ghost₁.toVec - ghost₂.toVec =
          ((cornerSystemMatrix ν dx dy)⁻¹ * cornerSystemMatrix ν dx dy) *ᵥ
            (ghost₁.toVec - ghost₂.toVec) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (cornerSystemMatrix ν dx dy)⁻¹ *ᵥ
            (cornerSystemMatrix ν dx dy *ᵥ (ghost₁.toVec - ghost₂.toVec)) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hdiff, Matrix.mulVec_zero]
  exact CornerGhostNodes.toVec_inj (sub_eq_zero.mp hzero)

/-- Characterization theorem: for $\nu \in (0, 1/2)$ and $dx, dy \neq 0$, a 7-tuple of corner
ghost values satisfies the boundary system if and only if it equals `solveCornerGhost`. -/
theorem isCornerGhostSolution_iff_eq_solveCornerGhost {ν dx dy : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2)
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (known : CornerKnownNodes) (load : CornerLoad)
    (ghost : CornerGhostNodes) :
    IsCornerGhostSolution ν dx dy known load ghost ↔
      ghost = solveCornerGhost ν dx dy known load := by
  constructor
  · intro h
    exact isCornerGhostSolution_unique hν0 hν1 hdx hdy h
      (isCornerGhostSolution_solveCornerGhost hν0 hν1 hdx hdy known load)
  · rintro rfl
    exact isCornerGhostSolution_solveCornerGhost hν0 hν1 hdx hdy known load

/-- Specialization of `solveCornerGhost` to homogeneous free-edge conditions $(G, H) = (0, 0)$. -/
theorem solveCornerGhost_zero_eq (ν dx dy : ℝ) (known : CornerKnownNodes) :
    solveCornerGhost ν dx dy known CornerLoad.zero =
      { E := 2 * known.O - known.W
        N := 2 * known.O - known.S
        NE := known.SE - known.SW + known.NW
        EE := (-4 * known.O + 4 * known.W + 2 * known.SE - 2 * known.SW) * (ν - 2) *
          dx ^ 2 / dy ^ 2 + (4 * known.O - 4 * known.W + known.WW)
        NN := (-4 * known.O + 4 * known.S + 2 * known.NW - 2 * known.SW) * (ν - 2) *
          dy ^ 2 / dx ^ 2 + (4 * known.O - 4 * known.S + known.SS)
        NNW := (ν - 2) * (2 * known.O - known.SWW - 2 * known.S - 2 * known.NW + 2 * known.SW +
          known.NWW) * dy ^ 2 / dx ^ 2 + (2 * known.NW - 2 * known.SW + known.SSW)
        SEE := (ν - 2) * (2 * known.O - 2 * known.W - 2 * known.SE + 2 * known.SW + known.SSE -
          known.SSW) * dx ^ 2 / dy ^ 2 + (known.SWW + 2 * known.SE - 2 * known.SW) } := by
  ext <;> simp [solveCornerGhost, CornerLoad.zero]

/-- Specialization of `solveCornerGhost` to pure constant bending moment $(G, H) = (G, 0)$. -/
theorem solveCornerGhost_pureMoment_eq (ν dx dy G : ℝ) (known : CornerKnownNodes) :
    solveCornerGhost ν dx dy known (CornerLoad.pureMoment G) =
      { E := 2 * known.O - known.W + G * dx ^ 2 / (ν + 1)
        N := 2 * known.O - known.S + G * dy ^ 2 / (ν + 1)
        NE := known.SE - known.SW + known.NW
        EE := (-4 * known.O + 4 * known.W + 2 * known.SE - 2 * known.SW) * (ν - 2) *
          dx ^ 2 / dy ^ 2 + (4 * known.O - 4 * known.W + known.WW) -
          (2 * G * dx ^ 4 * ν - 4 * G * dx ^ 4) / (dy ^ 2 * (ν + 1)) + 2 * G * dx ^ 2 / (ν + 1)
        NN := (-4 * known.O + 4 * known.S + 2 * known.NW - 2 * known.SW) * (ν - 2) *
          dy ^ 2 / dx ^ 2 + (4 * known.O - 4 * known.S + known.SS) -
          (2 * G * dy ^ 4 * ν - 4 * G * dy ^ 4) / (dx ^ 2 * (ν + 1)) + 2 * G * dy ^ 2 / (ν + 1)
        NNW := (ν - 2) * (2 * known.O - known.SWW - 2 * known.S - 2 * known.NW + 2 * known.SW +
          known.NWW) * dy ^ 2 / dx ^ 2 + (2 * known.NW - 2 * known.SW + known.SSW) +
          G * (-2 + ν) * dy ^ 4 / (dx ^ 2 * (ν + 1))
        SEE := (ν - 2) * (2 * known.O - 2 * known.W - 2 * known.SE + 2 * known.SW + known.SSE -
          known.SSW) * dx ^ 2 / dy ^ 2 + (known.SWW + 2 * known.SE - 2 * known.SW) +
          G * (-2 + ν) * dx ^ 4 / (dy ^ 2 * (ν + 1)) } := by
  ext <;> simp [solveCornerGhost, CornerLoad.pureMoment]

/-- Specialization of `solveCornerGhost` to pure constant transverse shear $(G, H) = (0, H)$. -/
theorem solveCornerGhost_pureShear_eq (ν dx dy H : ℝ) (known : CornerKnownNodes) :
    solveCornerGhost ν dx dy known (CornerLoad.pureShear H) =
      { E := 2 * known.O - known.W
        N := 2 * known.O - known.S
        NE := known.SE - known.SW + known.NW
        EE := (-4 * known.O + 4 * known.W + 2 * known.SE - 2 * known.SW) * (ν - 2) *
          dx ^ 2 / dy ^ 2 + (4 * known.O - 4 * known.W + known.WW) + 2 * H * dx ^ 3
        NN := (-4 * known.O + 4 * known.S + 2 * known.NW - 2 * known.SW) * (ν - 2) *
          dy ^ 2 / dx ^ 2 + (4 * known.O - 4 * known.S + known.SS) - 2 * H * dy ^ 3
        NNW := (ν - 2) * (2 * known.O - known.SWW - 2 * known.S - 2 * known.NW + 2 * known.SW +
          known.NWW) * dy ^ 2 / dx ^ 2 + (2 * known.NW - 2 * known.SW + known.SSW) - 2 * H * dy ^ 3
        SEE := (ν - 2) * (2 * known.O - 2 * known.W - 2 * known.SE + 2 * known.SW + known.SSE -
          known.SSW) * dx ^ 2 / dy ^ 2 + (known.SWW + 2 * known.SE - 2 * known.SW) +
          2 * H * dx ^ 3 } := by
  ext <;> simp [solveCornerGhost, CornerLoad.pureShear]

/-- Affine superposition principle decomposing the solution for `(known₁ + known₂, ⟨G, H⟩)` into
the pure-moment response on `known₁` plus the pure-shear response on `known₂`. -/
theorem solveCornerGhost_superposition (ν dx dy G H : ℝ) (known₁ known₂ : CornerKnownNodes) :
    solveCornerGhost ν dx dy (known₁ + known₂) ⟨G, H⟩ =
      solveCornerGhost ν dx dy known₁ (CornerLoad.pureMoment G) +
        solveCornerGhost ν dx dy known₂ (CornerLoad.pureShear H) := by
  ext <;>
    simp only [solveCornerGhost, CornerLoad.pureMoment, CornerLoad.pureShear,
      CornerKnownNodes.add_eq, CornerGhostNodes.add_eq, CornerKnownNodes.add,
      CornerGhostNodes.add] <;>
    ring

/-! ### Reflection Symmetry to the South-East Free-Free Corner -/

/-- Known nodal displacements at the twelve interior and first-row edge points surrounding the
south-east free-free corner $O$ between $\Gamma_S$ and $\Gamma_E$. -/
@[ext]
structure SECornerKnownNodes where
  /-- Displacement at the south-east corner node $O$. -/
  O : ℝ
  /-- Displacement one step west of $O$ along $\Gamma_S$. -/
  W : ℝ
  /-- Displacement two steps west of $O$ along $\Gamma_S$. -/
  WW : ℝ
  /-- Displacement one step north of $O$ along $\Gamma_E$. -/
  N : ℝ
  /-- Displacement two steps north of $O$ along $\Gamma_E$. -/
  NN : ℝ
  /-- Interior displacement one step north-west of $O$. -/
  NW : ℝ
  /-- First-row ghost displacement south-west of $O$ below $\Gamma_S$. -/
  SW : ℝ
  /-- First-row ghost displacement north-east of $O$ right of $\Gamma_E$. -/
  NE : ℝ
  /-- Interior displacement two steps north and one step west of $O$. -/
  NNW : ℝ
  /-- Interior displacement one step north and two steps west of $O$. -/
  NWW : ℝ
  /-- First-row ghost displacement one step south and two steps west of $O$. -/
  SWW : ℝ
  /-- First-row ghost displacement two steps north and one step east of $O$. -/
  NNE : ℝ

/-- The seven unknown ghost-point displacements surrounding the south-east free-free corner $O$
below $\Gamma_S$ and right of $\Gamma_E$. -/
@[ext]
structure SECornerGhostNodes where
  /-- Ghost displacement one step east of $O$. -/
  E : ℝ
  /-- Ghost displacement one step south of $O$. -/
  S : ℝ
  /-- Ghost displacement south-east of $O$. -/
  SE : ℝ
  /-- Ghost displacement two steps east of $O$. -/
  EE : ℝ
  /-- Ghost displacement two steps south of $O$. -/
  SS : ℝ
  /-- Ghost displacement two steps south and one step west of $O$. -/
  SSW : ℝ
  /-- Ghost displacement one step north and two steps east of $O$. -/
  NEE : ℝ

/-- North-south reflection of `SECornerKnownNodes` into `CornerKnownNodes`. -/
def SECornerKnownNodes.reflectNS (k : SECornerKnownNodes) : CornerKnownNodes where
  O := k.O
  W := k.W
  WW := k.WW
  S := k.N
  SS := k.NN
  SW := k.NW
  NW := k.SW
  SE := k.NE
  SSW := k.NNW
  SWW := k.NWW
  NWW := k.SWW
  SSE := k.NNE

theorem SECornerKnownNodes.reflectNS_def (k : SECornerKnownNodes) :
    k.reflectNS =
      { O := k.O, W := k.W, WW := k.WW, S := k.N, SS := k.NN, SW := k.NW
        NW := k.SW, SE := k.NE, SSW := k.NNW, SWW := k.NWW, NWW := k.SWW, SSE := k.NNE } := rfl

/-- North-south reflection of `SECornerGhostNodes` into `CornerGhostNodes`. -/
def SECornerGhostNodes.reflectNS (g : SECornerGhostNodes) : CornerGhostNodes where
  E := g.E
  N := g.S
  NE := g.SE
  EE := g.EE
  NN := g.SS
  NNW := g.SSW
  SEE := g.NEE

/-- North-south reflection of `CornerGhostNodes` into `SECornerGhostNodes`. -/
def CornerGhostNodes.reflectToSE (g : CornerGhostNodes) : SECornerGhostNodes where
  E := g.E
  S := g.N
  SE := g.NE
  EE := g.EE
  SS := g.NN
  SSW := g.NNW
  NEE := g.SEE

theorem CornerGhostNodes.reflectToSE_def (g : CornerGhostNodes) :
    g.reflectToSE =
      { E := g.E, S := g.N, SE := g.NE, EE := g.EE, SS := g.NN, SSW := g.NNW, NEE := g.SEE } := rfl

/-- Left-inverse property of `CornerGhostNodes.reflectToSE` on `SECornerGhostNodes.reflectNS`. -/
@[simp]
theorem SECornerGhostNodes.reflectToSE_reflectNS (g : SECornerGhostNodes) :
    g.reflectNS.reflectToSE = g := by
  ext <;> rfl

/-- Right-inverse property of `SECornerGhostNodes.reflectNS` on `CornerGhostNodes.reflectToSE`. -/
@[simp]
theorem CornerGhostNodes.reflectNS_reflectToSE (g : CornerGhostNodes) :
    g.reflectToSE.reflectNS = g := by
  ext <;> rfl

/-- The 7-equation finite difference corner system at the south-east free-free corner
(oriented with outward normal $-\hat{y}$ along $\Gamma_S$ and $+\hat{x}$ along $\Gamma_E$). -/
def IsSECornerGhostSolution (ν dx dy : ℝ) (known : SECornerKnownNodes) (load : CornerLoad)
    (ghost : SECornerGhostNodes) : Prop :=
  ν * (known.W - 2 * known.O + ghost.E) / dx ^ 2 +
      (ghost.S - 2 * known.O + known.N) / dy ^ 2 = load.G ∧
  (known.W - 2 * known.O + ghost.E) / dx ^ 2 +
      ν * (ghost.S - 2 * known.O + known.N) / dy ^ 2 = load.G ∧
  (known.NN - 2 * known.N + 2 * ghost.S - ghost.SS) / (2 * dy ^ 3) +
      (2 - ν) * (known.NE - ghost.SE - 2 * known.N + 2 * ghost.S + known.NW - known.SW) /
        (2 * dx ^ 2 * dy) = load.H ∧
  (known.NNW - 2 * known.NW + 2 * known.SW - ghost.SSW) / (2 * dy ^ 3) +
      (2 - ν) * (known.N - ghost.S - 2 * known.NW + 2 * known.SW + known.NWW - known.SWW) /
        (2 * dx ^ 2 * dy) = load.H ∧
  (ghost.EE - 2 * ghost.E + 2 * known.W - known.WW) / (2 * dx ^ 3) +
      (2 - ν) * (known.NE - known.NW - 2 * ghost.E + 2 * known.W + ghost.SE - known.SW) /
        (2 * dy ^ 2 * dx) = load.H ∧
  (ghost.NEE - 2 * known.NE + 2 * known.NW - known.NWW) / (2 * dx ^ 3) +
      (2 - ν) * (known.NNE - known.NNW - 2 * known.NE + 2 * known.NW + ghost.E - known.W) /
        (2 * dy ^ 2 * dx) = load.H ∧
  known.NE - ghost.SE - known.NW + known.SW = 0

/-- Reflection equivalence reducing the $\Gamma_S$–$\Gamma_E$ corner ghost system identically to
the $\Gamma_N$–$\Gamma_E$ corner ghost system via north-south reflection. -/
theorem isSECornerGhostSolution_iff_reflect (ν dx dy : ℝ) (known : SECornerKnownNodes)
    (load : CornerLoad) (ghost : SECornerGhostNodes) :
    IsSECornerGhostSolution ν dx dy known load ghost ↔
      IsCornerGhostSolution ν dx dy known.reflectNS load ghost.reflectNS := by
  rfl

/-- Closed-form solver for the seven ghost nodes at the south-east free-free corner obtained by
north-south reflection of `solveCornerGhost`. -/
def solveSECornerGhost (ν dx dy : ℝ) (known : SECornerKnownNodes) (load : CornerLoad) :
    SECornerGhostNodes :=
  (solveCornerGhost ν dx dy known.reflectNS load).reflectToSE

theorem solveSECornerGhost_def (ν dx dy : ℝ) (known : SECornerKnownNodes) (load : CornerLoad) :
    solveSECornerGhost ν dx dy known load =
      (solveCornerGhost ν dx dy known.reflectNS load).reflectToSE := rfl

/-- Existence and uniqueness of the closed-form solution at the south-east free-free corner. -/
theorem isSECornerGhostSolution_iff_eq_solveSECornerGhost {ν dx dy : ℝ} (hν0 : 0 < ν)
    (hν1 : ν < 1 / 2) (hdx : dx ≠ 0) (hdy : dy ≠ 0) (known : SECornerKnownNodes)
    (load : CornerLoad) (ghost : SECornerGhostNodes) :
    IsSECornerGhostSolution ν dx dy known load ghost ↔
      ghost = solveSECornerGhost ν dx dy known load := by
  rw [isSECornerGhostSolution_iff_reflect,
    isCornerGhostSolution_iff_eq_solveCornerGhost hν0 hν1 hdx hdy]
  constructor
  · intro h
    simpa [solveSECornerGhost] using congrArg CornerGhostNodes.reflectToSE h
  · rintro rfl
    simp [solveSECornerGhost]

/-! ### Counterexamples to Typographical Formulas in the Source Text -/

/-- The formula for $SEE$ printed in the source text under homogeneous edge conditions. -/
def paperReportedSEE0 (ν dx dy : ℝ) (known : CornerKnownNodes) : ℝ :=
  ((ν - 2) * (2 * known.O - known.W - 2 * known.SE + 2 * known.SW + 2 * known.SSE - known.SSW) *
    dy ^ 2) / dx ^ 2 + (2 * known.SWW + 2 * known.SE - 2 * known.SW)

/-- The formula for $NN$ printed in the source text under pure constant shear loading $H$. -/
def paperReportedNNH (ν dx dy : ℝ) (known : CornerKnownNodes) (H : ℝ) : ℝ :=
  ((-4 * known.O + 4 * known.S + 2 * known.NW - 2 * known.SW) * (ν - 2) * dy ^ 2) / dx ^ 2 +
    (4 * known.O - 4 * known.S + known.SS) - 2 * H * dx ^ 3

/-- Counterexample showing that replacing $SEE$ with `paperReportedSEE0` violates the sixth
corner boundary equation even when the remaining six ghost nodes take their exact values. -/
theorem not_isCornerGhostSolution_paperReportedSEE0 :
    let ν : ℝ := 3 / 10
    let dx : ℝ := 1 / 5
    let dy : ℝ := 1 / 7
    let known : CornerKnownNodes :=
      { O := 0, W := 1, WW := 0, S := 0, SS := 0, SW := 0, NW := 0, SE := 0, SSW := 0, SWW := 0
        NWW := 0, SSE := 0 }
    let sol := solveCornerGhost ν dx dy known CornerLoad.zero
    let bad : CornerGhostNodes := { sol with SEE := paperReportedSEE0 ν dx dy known }
    ¬ IsCornerGhostSolution ν dx dy known CornerLoad.zero bad := by
  intro ν dx dy known sol bad h
  rcases h with ⟨_, _, _, _, _, h6, _⟩
  dsimp [bad, sol, solveCornerGhost, paperReportedSEE0, CornerLoad.zero, known, ν, dx, dy] at h6
  norm_num at h6

/-- Counterexample showing that replacing $NN$ with `paperReportedNNH` violates the third
corner boundary equation under pure shear $H = 1$ when $dx \neq dy$. -/
theorem not_isCornerGhostSolution_paperReportedNNH :
    let ν : ℝ := 3 / 10
    let dx : ℝ := 1 / 5
    let dy : ℝ := 1 / 7
    let H : ℝ := 1
    let known : CornerKnownNodes := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let sol := solveCornerGhost ν dx dy known (CornerLoad.pureShear H)
    let bad : CornerGhostNodes := { sol with NN := paperReportedNNH ν dx dy known H }
    ¬ IsCornerGhostSolution ν dx dy known (CornerLoad.pureShear H) bad := by
  intro ν dx dy H known sol bad h
  rcases h with ⟨_, _, h3, _, _, _, _⟩
  dsimp [bad, sol, solveCornerGhost, paperReportedNNH, CornerLoad.pureShear, known,
    ν, dx, dy, H] at h3
  norm_num at h3

/-- The formula for $NNW$ printed in the source text under pure constant shear loading $H$. -/
def paperReportedNNWH (ν dx dy : ℝ) (known : CornerKnownNodes) (H : ℝ) : ℝ :=
  (ν - 2) * (2 * known.O - known.SWW - 2 * known.S - 2 * known.NW + 2 * known.SW + known.NWW) *
    dy ^ 2 / dx ^ 2 + (2 * known.NW - 2 * known.SW + known.SSW) - 2 * H * dx ^ 3

/-- Counterexample showing that replacing $NNW$ with `paperReportedNNWH` violates the fourth
corner boundary equation under pure shear $H = 1$ when $dx \neq dy$. -/
theorem not_isCornerGhostSolution_paperReportedNNWH :
    let ν : ℝ := 3 / 10
    let dx : ℝ := 1 / 5
    let dy : ℝ := 1 / 7
    let H : ℝ := 1
    let known : CornerKnownNodes := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let sol := solveCornerGhost ν dx dy known (CornerLoad.pureShear H)
    let bad : CornerGhostNodes := { sol with NNW := paperReportedNNWH ν dx dy known H }
    ¬ IsCornerGhostSolution ν dx dy known (CornerLoad.pureShear H) bad := by
  intro ν dx dy H known sol bad h
  rcases h with ⟨_, _, _, h4, _, _, _⟩
  dsimp [bad, sol, solveCornerGhost, paperReportedNNWH, CornerLoad.pureShear, known,
    ν, dx, dy, H] at h4
  norm_num at h4

end Papers.arxiv_2110_03503
