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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Fourth-Order Compact Helmholtz Scheme and Sommerfeld Boundary Stencils

This module formalizes the fourth-order nine-point compact finite-difference scheme for the
two-dimensional Helmholtz equation, its directional Taylor remainder calculus and $\mathcal{O}(h^4)$
interior truncation consistency, and both the verbatim printed and sharp fourth-order half-node
Sommerfeld boundary discretizations for the discrete auxiliary problem under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_12172.gridPoint2D`, `Papers.arxiv_2103_12172.sampleZ`,
  `Papers.arxiv_2103_12172.sampleGrid`, `Papers.arxiv_2103_12172.extendGridZ`:
  uniform two-dimensional Cartesian grid coordinates and sampling operators.
* `Papers.arxiv_2103_12172.compactHelmholtzStencilZ`,
  `Papers.arxiv_2103_12172.compactHelmholtzLHS`,
  `Papers.arxiv_2103_12172.compactHelmholtzRHSZ`,
  `Papers.arxiv_2103_12172.compactHelmholtzRHS`:
  nine-node compact Helmholtz operator $\mathcal{L}^{(h)}$ and five-node right-hand side stencil
  $\mathcal{B}^{(h)}$.
* `Papers.arxiv_2103_12172.compactHelmholtz_truncation_bound`,
  `Papers.arxiv_2103_12172.compactHelmholtz_truncation_isBigO`:
  explicit sixth-derivative Taylor remainder bound and $\mathcal{O}(h^4)$ truncation consistency of
  the compact Helmholtz scheme.
* `Papers.arxiv_2103_12172.halfNodeAvgXZ`, `Papers.arxiv_2103_12172.halfNodeAvgX`,
  `Papers.arxiv_2103_12172.printedSommerfeldRightZ`,
  `Papers.arxiv_2103_12172.printedSommerfeldLeftZ`,
  `Papers.arxiv_2103_12172.printedSommerfeldRight`,
  `Papers.arxiv_2103_12172.printedSommerfeldLeft`,
  `Papers.arxiv_2103_12172.sommerfeldRight4Z`,
  `Papers.arxiv_2103_12172.sommerfeldLeft4Z`,
  `Papers.arxiv_2103_12172.sommerfeldRight4`,
  `Papers.arxiv_2103_12172.sommerfeldLeft4`:
  half-node averages, verbatim printed Sommerfeld boundary stencils, and sharp fourth-order
  Britt--Tsynkov--Turkel Sommerfeld boundary discretizations.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  * ``, ``, `` (lines 404--415, 487--493):
    fourth-order compact nine-point Helmholtz scheme and five-point right-hand side stencil.
  * ``, ``, ``,
    ``, `` (lines 456--486):
    discrete auxiliary problem stencils and horizontal Sommerfeld boundary operators.

## Formalization Notes

* In `arXiv:2103.12172v1`, `` and ``
  (lines 470--480), the leading term inside $\pm i k (\cdots)$ is printed as the difference
  quotient $(u_{M,n} - u_{M-1,n}) / h$ (and $(u_{1,n} - u_{0,n}) / h$) rather than the half-node
  average $u_{M - 1/2, n}$ (and $u_{1/2, n}$), and the higher-order tangential/wavenumber weights
  are printed as $-1/(6h)$, $-k^2 h / 24$, and $1/2$ rather than $+1/(24h)$, $+k^2 h / 24$, and
  $1/8$ from the cited Britt--Tsynkov--Turkel derivation. Both the verbatim printed formulas
  (`printedSommerfeldRight`, `printedSommerfeldLeft`) and the fourth-order accurate formulas
  (`sommerfeldRight4`, `sommerfeldLeft4`) are defined here; see
  `Papers.arxiv_2103_12172.SommerfeldConsistency` for the standing-assumption-compliant witness
  and $\mathcal{O}(h^4)$ consistency proofs.
-/

public section

open Filter Set
open scoped Asymptotics ContDiff InnerProductSpace Laplacian Matrix Topology

namespace Papers.arxiv_2103_12172

/-! ### 1. Cartesian Grids and Fourth-Order Compact 9-Point Helmholtz Scheme -/

/-- Two-dimensional uniform Cartesian grid point `(x₀ + m h, y₀ + n h)` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridPoint2D (x₀ y₀ h : ℝ) (m n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x₀ + (m : ℝ) * h, y₀ + (n : ℝ) * h]

/-- Definitional unfolding of `gridPoint2D`. -/
theorem gridPoint2D_def (x₀ y₀ h : ℝ) (m n : ℤ) :
    gridPoint2D x₀ y₀ h m n = !₂[x₀ + (m : ℝ) * h, y₀ + (n : ℝ) * h] :=
  by rfl

/-- First coordinate of `gridPoint2D`. -/
@[simp, grind =]
theorem gridPoint2D_zero (x₀ y₀ h : ℝ) (m n : ℤ) :
    gridPoint2D x₀ y₀ h m n 0 = x₀ + (m : ℝ) * h :=
  by rfl

/-- Second coordinate of `gridPoint2D`. -/
@[simp, grind =]
theorem gridPoint2D_one (x₀ y₀ h : ℝ) (m n : ℤ) :
    gridPoint2D x₀ y₀ h m n 1 = y₀ + (n : ℝ) * h :=
  by rfl

/-- Whole-lattice sampling of a continuum function `u : EuclideanSpace ℝ (Fin 2) → ℂ` on the
Cartesian grid `(x₀ + m h, y₀ + n h)`. -/
noncomputable def sampleZ (x₀ y₀ h : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) : ℤ × ℤ → ℂ :=
  fun p ↦ u (gridPoint2D x₀ y₀ h p.1 p.2)

/-- Definitional unfolding of `sampleZ`. -/
theorem sampleZ_def (x₀ y₀ h : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    sampleZ x₀ y₀ h u = fun p ↦ u (gridPoint2D x₀ y₀ h p.1 p.2) :=
  by rfl

/-- Pointwise evaluation of `sampleZ`. -/
@[simp, grind =]
theorem sampleZ_apply (x₀ y₀ h : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) (p : ℤ × ℤ) :
    sampleZ x₀ y₀ h u p = u (gridPoint2D x₀ y₀ h p.1 p.2) :=
  by rfl

/-- Finite rectangular Cartesian grid sampling of `u : EuclideanSpace ℝ (Fin 2) → ℂ` on
`Fin P × Fin Q` with origin `(x₀, y₀)` and step size `h`. -/
noncomputable def sampleGrid {P Q : ℕ} (x₀ y₀ h : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) : Fin P × Fin Q → ℂ :=
  fun p ↦ u (gridPoint2D x₀ y₀ h p.1.1 p.2.1)

/-- Definitional unfolding of `sampleGrid`. -/
theorem sampleGrid_def {P Q : ℕ} (x₀ y₀ h : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℂ) :
    sampleGrid (P := P) (Q := Q) x₀ y₀ h u =
      fun p ↦ u (gridPoint2D x₀ y₀ h p.1.1 p.2.1) :=
  by rfl

/-- Pointwise evaluation of `sampleGrid`. -/
@[simp, grind =]
theorem sampleGrid_apply {P Q : ℕ} (x₀ y₀ h : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (p : Fin P × Fin Q) :
    sampleGrid x₀ y₀ h u p = u (gridPoint2D x₀ y₀ h p.1.1 p.2.1) :=
  by rfl

/-- Zero-extension of a finite grid function `Fin P × Fin Q → ℂ` to the integer lattice `ℤ × ℤ`. -/
def extendGridZ {P Q : ℕ} (u : Fin P × Fin Q → ℂ) : ℤ × ℤ → ℂ :=
  fun p ↦
    if hm : 0 ≤ p.1 ∧ p.1 < (P : ℤ) then
      if hn : 0 ≤ p.2 ∧ p.2 < (Q : ℤ) then
        u (⟨p.1.toNat, (Int.toNat_lt hm.1).mpr hm.2⟩,
          ⟨p.2.toNat, (Int.toNat_lt hn.1).mpr hn.2⟩)
      else 0
    else 0

/-- Definitional unfolding of `extendGridZ`. -/
theorem extendGridZ_def {P Q : ℕ} (u : Fin P × Fin Q → ℂ) :
    extendGridZ u = fun p ↦
      if hm : 0 ≤ p.1 ∧ p.1 < (P : ℤ) then
        if hn : 0 ≤ p.2 ∧ p.2 < (Q : ℤ) then
          u (⟨p.1.toNat, (Int.toNat_lt hm.1).mpr hm.2⟩,
            ⟨p.2.toNat, (Int.toNat_lt hn.1).mpr hn.2⟩)
        else 0
      else 0 :=
  by rfl

/-- Evaluating `extendGridZ u` at a cast `Fin P × Fin Q` pair recovers `u`. -/
@[simp, grind =]
theorem extendGridZ_coe {P Q : ℕ} (u : Fin P × Fin Q → ℂ) (i : Fin P) (j : Fin Q) :
    extendGridZ u ((i.1 : ℤ), (j.1 : ℤ)) = u (i, j) := by
  have hm : (0 : ℤ) ≤ i.1 ∧ (i.1 : ℤ) < (P : ℤ) := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr i.isLt⟩
  have hn : (0 : ℤ) ≤ j.1 ∧ (j.1 : ℤ) < (Q : ℤ) := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr j.isLt⟩
  simp [extendGridZ, hm, hn]

/-- Nine-node fourth-order compact Helmholtz left-hand side stencil $\mathcal{L}^{(h)}$ on the
integer lattice `ℤ × ℤ` with uniform step size `h` and wavenumber `k`. -/
noncomputable def compactHelmholtzStencilZ (h : ℝ) (k : ℂ) (u : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  (1 / (h : ℂ) ^ 2) *
      (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1) -
        4 * u (p.1, p.2)) +
    (1 / (6 * (h : ℂ) ^ 2)) *
      (u (p.1 + 1, p.2 + 1) + u (p.1 - 1, p.2 + 1) + u (p.1 + 1, p.2 - 1) +
        u (p.1 - 1, p.2 - 1) + 4 * u (p.1, p.2) -
        2 * (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1))) +
    (k ^ 2 / 12) *
      (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1) +
        8 * u (p.1, p.2))

/-- Definitional unfolding of `compactHelmholtzStencilZ`. -/
theorem compactHelmholtzStencilZ_def (h : ℝ) (k : ℂ) (u : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    compactHelmholtzStencilZ h k u p =
      (1 / (h : ℂ) ^ 2) *
          (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1) -
            4 * u (p.1, p.2)) +
        (1 / (6 * (h : ℂ) ^ 2)) *
          (u (p.1 + 1, p.2 + 1) + u (p.1 - 1, p.2 + 1) + u (p.1 + 1, p.2 - 1) +
            u (p.1 - 1, p.2 - 1) + 4 * u (p.1, p.2) -
            2 * (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1))) +
        (k ^ 2 / 12) *
          (u (p.1 + 1, p.2) + u (p.1 - 1, p.2) + u (p.1, p.2 + 1) + u (p.1, p.2 - 1) +
            8 * u (p.1, p.2)) :=
  by rfl

/-- Nine-node fourth-order compact Helmholtz left-hand side operator $\mathcal{L}^{(h)}$ mapping a
grid function on `Fin (M + 2) × Fin (N + 2)` to its values on the `Fin M × Fin N` interior nodes. -/
noncomputable def compactHelmholtzLHS {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) : Fin M × Fin N → ℂ :=
  fun p ↦
    let mL : Fin (M + 2) := p.1.castSucc.castSucc
    let mC : Fin (M + 2) := p.1.succ.castSucc
    let mR : Fin (M + 2) := p.1.succ.succ
    let nB : Fin (N + 2) := p.2.castSucc.castSucc
    let nC : Fin (N + 2) := p.2.succ.castSucc
    let nT : Fin (N + 2) := p.2.succ.succ
    (1 / (h : ℂ) ^ 2) *
        (u (mR, nC) + u (mL, nC) + u (mC, nT) + u (mC, nB) - 4 * u (mC, nC)) +
      (1 / (6 * (h : ℂ) ^ 2)) *
        (u (mR, nT) + u (mL, nT) + u (mR, nB) + u (mL, nB) + 4 * u (mC, nC) -
          2 * (u (mR, nC) + u (mL, nC) + u (mC, nT) + u (mC, nB))) +
      (k ^ 2 / 12) *
        (u (mR, nC) + u (mL, nC) + u (mC, nT) + u (mC, nB) + 8 * u (mC, nC))

/-- Definitional unfolding of `compactHelmholtzLHS`. -/
theorem compactHelmholtzLHS_def {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (p : Fin M × Fin N) :
    compactHelmholtzLHS h k u p =
      (1 / (h : ℂ) ^ 2) *
          (u (p.1.succ.succ, p.2.succ.castSucc) + u (p.1.castSucc.castSucc, p.2.succ.castSucc) +
            u (p.1.succ.castSucc, p.2.succ.succ) + u (p.1.succ.castSucc, p.2.castSucc.castSucc) -
            4 * u (p.1.succ.castSucc, p.2.succ.castSucc)) +
        (1 / (6 * (h : ℂ) ^ 2)) *
          (u (p.1.succ.succ, p.2.succ.succ) + u (p.1.castSucc.castSucc, p.2.succ.succ) +
            u (p.1.succ.succ, p.2.castSucc.castSucc) +
            u (p.1.castSucc.castSucc, p.2.castSucc.castSucc) +
            4 * u (p.1.succ.castSucc, p.2.succ.castSucc) -
            2 * (u (p.1.succ.succ, p.2.succ.castSucc) +
              u (p.1.castSucc.castSucc, p.2.succ.castSucc) +
              u (p.1.succ.castSucc, p.2.succ.succ) +
              u (p.1.succ.castSucc, p.2.castSucc.castSucc))) +
        (k ^ 2 / 12) *
          (u (p.1.succ.succ, p.2.succ.castSucc) + u (p.1.castSucc.castSucc, p.2.succ.castSucc) +
            u (p.1.succ.castSucc, p.2.succ.succ) + u (p.1.succ.castSucc, p.2.castSucc.castSucc) +
            8 * u (p.1.succ.castSucc, p.2.succ.castSucc)) :=
  by rfl

/-- Agreement between `compactHelmholtzLHS` on `Fin (M + 2) × Fin (N + 2)` and the whole-lattice
stencil `compactHelmholtzStencilZ` on `extendGridZ u` at every interior node. -/
@[simp]
theorem compactHelmholtzStencilZ_extendGridZ {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (p : Fin M × Fin N) :
    compactHelmholtzStencilZ h k (extendGridZ u) ((p.1.1 : ℤ) + 1, (p.2.1 : ℤ) + 1) =
      compactHelmholtzLHS h k u p := by
  have hmR : ((p.1.1 : ℤ) + 1 + 1) = ((p.1.succ.succ.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  have hmL : ((p.1.1 : ℤ) + 1 - 1) = ((p.1.castSucc.castSucc.1 : ℕ) : ℤ) := by simp
  have hmC : ((p.1.1 : ℤ) + 1) = ((p.1.succ.castSucc.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  have hnT : ((p.2.1 : ℤ) + 1 + 1) = ((p.2.succ.succ.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  have hnB : ((p.2.1 : ℤ) + 1 - 1) = ((p.2.castSucc.castSucc.1 : ℕ) : ℤ) := by simp
  have hnC : ((p.2.1 : ℤ) + 1) = ((p.2.succ.castSucc.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  rw [compactHelmholtzStencilZ_def, compactHelmholtzLHS_def]
  dsimp only
  rw [hmR, hmL, hmC, hnT, hnB, hnC]
  simp only [extendGridZ_coe]

/-- Agreement between `compactHelmholtzLHS` on a restricted lattice function and
`compactHelmholtzStencilZ` at every interior node. -/
@[simp]
theorem compactHelmholtzLHS_comp_coe {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : ℤ × ℤ → ℂ) (p : Fin M × Fin N) :
    compactHelmholtzLHS h k (fun q : Fin (M + 2) × Fin (N + 2) ↦ u (q.1.1, q.2.1)) p =
      compactHelmholtzStencilZ h k u ((p.1.1 : ℤ) + 1, (p.2.1 : ℤ) + 1) := by
  simp only [compactHelmholtzLHS_def, compactHelmholtzStencilZ_def, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Agreement between `compactHelmholtzLHS` on `sampleGrid` and `compactHelmholtzStencilZ` on
`sampleZ` at every interior node. -/
@[simp]
theorem compactHelmholtzLHS_sampleGrid {M N : ℕ} (x₀ y₀ h : ℝ) (k : ℂ)
    (u : EuclideanSpace ℝ (Fin 2) → ℂ) (p : Fin M × Fin N) :
    compactHelmholtzLHS h k (sampleGrid (P := M + 2) (Q := N + 2) x₀ y₀ h u) p =
      compactHelmholtzStencilZ h k (sampleZ x₀ y₀ h u) ((p.1.1 : ℤ) + 1, (p.2.1 : ℤ) + 1) := by
  exact compactHelmholtzLHS_comp_coe h k (sampleZ x₀ y₀ h u) p

@[simp]
theorem compactHelmholtzLHS_zero {M N : ℕ} (h : ℝ) (k : ℂ) :
    compactHelmholtzLHS h k (0 : Fin (M + 2) × Fin (N + 2) → ℂ) = 0 := by
  ext p; simp [compactHelmholtzLHS_def]

@[simp]
theorem compactHelmholtzLHS_add {M N : ℕ} (h : ℝ) (k : ℂ)
    (u v : Fin (M + 2) × Fin (N + 2) → ℂ) :
    compactHelmholtzLHS h k (u + v) = compactHelmholtzLHS h k u + compactHelmholtzLHS h k v := by
  ext p; simp only [compactHelmholtzLHS_def, Pi.add_apply]; ring

@[simp]
theorem compactHelmholtzLHS_sub {M N : ℕ} (h : ℝ) (k : ℂ)
    (u v : Fin (M + 2) × Fin (N + 2) → ℂ) :
    compactHelmholtzLHS h k (u - v) = compactHelmholtzLHS h k u - compactHelmholtzLHS h k v := by
  ext p; simp only [compactHelmholtzLHS_def, Pi.sub_apply]; ring

@[simp]
theorem compactHelmholtzLHS_smul {M N : ℕ} (h : ℝ) (k c : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    compactHelmholtzLHS h k (c • u) = c • compactHelmholtzLHS h k u := by
  ext p; simp only [compactHelmholtzLHS_def, Pi.smul_apply, smul_eq_mul]; ring

/-- `compactHelmholtzLHS` bundled as a `ℂ`-linear map from `Fin (M + 2) × Fin (N + 2) → ℂ` to
`Fin M × Fin N → ℂ`. -/
noncomputable def compactHelmholtzLHSLinearMap (M N : ℕ) (h : ℝ) (k : ℂ) :
    (Fin (M + 2) × Fin (N + 2) → ℂ) →ₗ[ℂ] (Fin M × Fin N → ℂ) where
  toFun := compactHelmholtzLHS h k
  map_add' := by exact compactHelmholtzLHS_add h k
  map_smul' c u := by exact compactHelmholtzLHS_smul h k c u

@[simp, grind =]
theorem compactHelmholtzLHSLinearMap_apply (M N : ℕ) (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) :
    compactHelmholtzLHSLinearMap M N h k u = compactHelmholtzLHS h k u :=
  by rfl

/-- Five-node compact right-hand side source stencil $\mathcal{B}^{(h)}$ on `ℤ × ℤ`. -/
noncomputable def compactHelmholtzRHSZ (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  f p +
    (1 / 12 : ℂ) *
      (f (p.1 + 1, p.2) + f (p.1 - 1, p.2) + f (p.1, p.2 + 1) + f (p.1, p.2 - 1) - 4 * f p)

/-- Definitional unfolding of `compactHelmholtzRHSZ`. -/
theorem compactHelmholtzRHSZ_def (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    compactHelmholtzRHSZ f p =
      f p +
        (1 / 12 : ℂ) *
          (f (p.1 + 1, p.2) + f (p.1 - 1, p.2) + f (p.1, p.2 + 1) + f (p.1, p.2 - 1) - 4 * f p) :=
  by rfl

/-- When the source vanishes identically, `compactHelmholtzRHSZ 0 = 0`. -/
@[simp]
theorem compactHelmholtzRHSZ_zero : compactHelmholtzRHSZ 0 = 0 := by
  ext p; simp [compactHelmholtzRHSZ_def]

/-- Five-node compact right-hand side source operator $\mathcal{B}^{(h)}$ mapping a grid source on
`Fin (M + 2) × Fin (N + 2)` to the `Fin M × Fin N` interior nodes. -/
noncomputable def compactHelmholtzRHS {M N : ℕ}
    (f : Fin (M + 2) × Fin (N + 2) → ℂ) : Fin M × Fin N → ℂ :=
  fun p ↦
    let mL : Fin (M + 2) := p.1.castSucc.castSucc
    let mC : Fin (M + 2) := p.1.succ.castSucc
    let mR : Fin (M + 2) := p.1.succ.succ
    let nB : Fin (N + 2) := p.2.castSucc.castSucc
    let nC : Fin (N + 2) := p.2.succ.castSucc
    let nT : Fin (N + 2) := p.2.succ.succ
    f (mC, nC) +
      (1 / 12 : ℂ) * (f (mR, nC) + f (mL, nC) + f (mC, nT) + f (mC, nB) - 4 * f (mC, nC))

/-- Definitional unfolding of `compactHelmholtzRHS`. -/
theorem compactHelmholtzRHS_def {M N : ℕ}
    (f : Fin (M + 2) × Fin (N + 2) → ℂ) (p : Fin M × Fin N) :
    compactHelmholtzRHS f p =
      f (p.1.succ.castSucc, p.2.succ.castSucc) +
        (1 / 12 : ℂ) *
          (f (p.1.succ.succ, p.2.succ.castSucc) + f (p.1.castSucc.castSucc, p.2.succ.castSucc) +
            f (p.1.succ.castSucc, p.2.succ.succ) + f (p.1.succ.castSucc, p.2.castSucc.castSucc) -
            4 * f (p.1.succ.castSucc, p.2.succ.castSucc)) :=
  by rfl

/-- For a homogeneous Helmholtz equation (`f = 0`), the five-node right-hand side stencil vanishes
identically. -/
@[simp]
theorem compactHelmholtzRHS_zero {M N : ℕ} :
    compactHelmholtzRHS (0 : Fin (M + 2) × Fin (N + 2) → ℂ) = 0 := by
  ext p; simp [compactHelmholtzRHS_def]

@[simp]
theorem compactHelmholtzRHS_add {M N : ℕ} (f g : Fin (M + 2) × Fin (N + 2) → ℂ) :
    compactHelmholtzRHS (f + g) = compactHelmholtzRHS f + compactHelmholtzRHS g := by
  ext p; simp only [compactHelmholtzRHS_def, Pi.add_apply]; ring

@[simp]
theorem compactHelmholtzRHS_sub {M N : ℕ} (f g : Fin (M + 2) × Fin (N + 2) → ℂ) :
    compactHelmholtzRHS (f - g) = compactHelmholtzRHS f - compactHelmholtzRHS g := by
  ext p; simp only [compactHelmholtzRHS_def, Pi.sub_apply]; ring

@[simp]
theorem compactHelmholtzRHS_smul {M N : ℕ} (c : ℂ) (f : Fin (M + 2) × Fin (N + 2) → ℂ) :
    compactHelmholtzRHS (c • f) = c • compactHelmholtzRHS f := by
  ext p; simp only [compactHelmholtzRHS_def, Pi.smul_apply, smul_eq_mul]; ring

/-- `compactHelmholtzRHS` bundled as a `ℂ`-linear map. -/
noncomputable def compactHelmholtzRHSLinearMap (M N : ℕ) :
    (Fin (M + 2) × Fin (N + 2) → ℂ) →ₗ[ℂ] (Fin M × Fin N → ℂ) where
  toFun := compactHelmholtzRHS
  map_add' := by exact compactHelmholtzRHS_add
  map_smul' c f := by exact compactHelmholtzRHS_smul c f

@[simp, grind =]
theorem compactHelmholtzRHSLinearMap_apply (M N : ℕ) (f : Fin (M + 2) × Fin (N + 2) → ℂ) :
    compactHelmholtzRHSLinearMap M N f = compactHelmholtzRHS f :=
  by rfl

/-- Agreement between `compactHelmholtzRHS` and `compactHelmholtzRHSZ` on `extendGridZ f`. -/
@[simp]
theorem compactHelmholtzRHSZ_extendGridZ {M N : ℕ}
    (f : Fin (M + 2) × Fin (N + 2) → ℂ) (p : Fin M × Fin N) :
    compactHelmholtzRHSZ (extendGridZ f) ((p.1.1 : ℤ) + 1, (p.2.1 : ℤ) + 1) =
      compactHelmholtzRHS f p := by
  have hmR : ((p.1.1 : ℤ) + 1 + 1) = ((p.1.succ.succ.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  have hmL : ((p.1.1 : ℤ) + 1 - 1) = ((p.1.castSucc.castSucc.1 : ℕ) : ℤ) := by simp
  have hmC : ((p.1.1 : ℤ) + 1) = ((p.1.succ.castSucc.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  have hnT : ((p.2.1 : ℤ) + 1 + 1) = ((p.2.succ.succ.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  have hnB : ((p.2.1 : ℤ) + 1 - 1) = ((p.2.castSucc.castSucc.1 : ℕ) : ℤ) := by simp
  have hnC : ((p.2.1 : ℤ) + 1) = ((p.2.succ.castSucc.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  rw [compactHelmholtzRHSZ_def, compactHelmholtzRHS_def]
  dsimp only
  rw [hmR, hmL, hmC, hnT, hnB, hnC]
  simp only [extendGridZ_coe]

/-- Agreement between `compactHelmholtzRHS` on `sampleGrid` and `compactHelmholtzRHSZ` on
`sampleZ`. -/
@[simp]
theorem compactHelmholtzRHS_sampleGrid {M N : ℕ} (x₀ y₀ h : ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (p : Fin M × Fin N) :
    compactHelmholtzRHS (sampleGrid (P := M + 2) (Q := N + 2) x₀ y₀ h f) p =
      compactHelmholtzRHSZ (sampleZ x₀ y₀ h f) ((p.1.1 : ℤ) + 1, (p.2.1 : ℤ) + 1) := by
  simp only [compactHelmholtzRHS_def, compactHelmholtzRHSZ_def, sampleGrid_apply, sampleZ_apply,
    Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring_nf

/-! ### 1B. Directional Taylor Calculus and Fourth-Order Truncation Consistency -/

/-- Horizontal unit basis vector `e₀ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e0Vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- Definitional unfolding of `e0Vec`. -/
theorem e0Vec_def : e0Vec = EuclideanSpace.single 0 1 :=
  by rfl

@[simp, grind =]
theorem e0Vec_zero : e0Vec 0 = 1 := by simp [e0Vec]

@[simp, grind =]
theorem e0Vec_one : e0Vec 1 = 0 := by simp [e0Vec]

@[simp]
theorem norm_e0Vec : ‖e0Vec‖ = 1 := by simp [e0Vec]

/-- Vertical unit basis vector `e₁ = (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def e1Vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- Definitional unfolding of `e1Vec`. -/
theorem e1Vec_def : e1Vec = EuclideanSpace.single 1 1 :=
  by rfl

@[simp, grind =]
theorem e1Vec_zero : e1Vec 0 = 0 := by simp [e1Vec]

@[simp, grind =]
theorem e1Vec_one : e1Vec 1 = 1 := by simp [e1Vec]

@[simp]
theorem norm_e1Vec : ‖e1Vec‖ = 1 := by simp [e1Vec]

private lemma gridPoint2D_shift (x₀ y₀ h : ℝ) (m n : ℤ) (a b : ℝ) :
    gridPoint2D x₀ y₀ h m n + (a * h) • e0Vec + (b * h) • e1Vec =
      !₂[x₀ + ((m : ℝ) + a) * h, y₀ + ((n : ℝ) + b) * h] := by
  ext i; fin_cases i <;> simp [gridPoint2D] <;> ring

private lemma gridPoint2D_int_shift (x₀ y₀ h : ℝ) (m n dm dn : ℤ) :
    gridPoint2D x₀ y₀ h (m + dm) (n + dn) =
      gridPoint2D x₀ y₀ h m n + ((dm : ℝ) * h) • e0Vec + ((dn : ℝ) * h) • e1Vec := by
  rw [gridPoint2D_shift]; ext i; fin_cases i <;> simp [gridPoint2D, Int.cast_add]

/-- Decomposition of the planar Laplacian into second directional derivatives along `e0Vec` and
`e1Vec`. -/
theorem laplacian_eq_along_two {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiff ℝ 2 u)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Δ u p =
      TauCeti.iteratedFDerivAlong ℝ [e0Vec, e0Vec] u p +
        TauCeti.iteratedFDerivAlong ℝ [e1Vec, e1Vec] u p := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 2) ℝ)) p, Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply]
  have h0 : (![e0Vec, e0Vec] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = fun _ ↦ e0Vec := by
    ext i; fin_cases i <;> rfl
  have h1 : (![e1Vec, e1Vec] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = fun _ ↦ e1Vec := by
    ext i; fin_cases i <;> rfl
  change iteratedFDeriv ℝ 2 u p ![e0Vec, e0Vec] + iteratedFDeriv ℝ 2 u p ![e1Vec, e1Vec] = _
  rw [h0, h1, ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hu,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hu]
  rfl

/-- One-dimensional `r`-th derivative along the ray `s ↦ p + s • v` equals the iterated directional
derivative along `List.replicate r v`. -/
theorem iteratedDeriv_ray_eq_along {u : EuclideanSpace ℝ (Fin 2) → ℂ} {k r : ℕ}
    (hu : ContDiff ℝ k u) (hr : r ≤ k) (p v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    iteratedDeriv r (fun s : ℝ ↦ u (p + s • v)) t =
      TauCeti.iteratedFDerivAlong ℝ (List.replicate r v) u (p + t • v) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ p + L s
  have hφ : ∀ s, HasFDerivAt φ L s := fun s ↦ L.hasFDerivAt.const_add p
  have hu_r : ContDiff ℝ r u := hu.of_le (by exact_mod_cast hr)
  have hcomp_cd : ContDiff ℝ r (fun s : ℝ ↦ u (φ s)) :=
    hu_r.comp (contDiff_const.add L.contDiff)
  have h1 : iteratedDeriv r (fun s : ℝ ↦ u (p + s • v)) t =
      TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun _ : Fin r ↦ (1 : ℝ))
        (fun s : ℝ ↦ u (φ s)) t := by
    rw [TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hcomp_cd,
      iteratedDeriv_eq_iteratedFDeriv]; rfl
  rw [h1, List.ofFn_const,
    TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ hu_r (List.replicate r (1 : ℝ))
      (by simp) t]
  have hL1 : L 1 = v := by simp [L]
  simp [φ, L, hL1]

private lemma iteratedFDerivAlong_replicate_neg {u : EuclideanSpace ℝ (Fin 2) → ℂ} {r : ℕ}
    (hu : ContDiff ℝ r u) (v : EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.iteratedFDerivAlong ℝ (List.replicate r (-v)) u p =
      ((-1 : ℝ) ^ r) • TauCeti.iteratedFDerivAlong ℝ (List.replicate r v) u p := by
  rw [← List.ofFn_const, ← List.ofFn_const,
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hu,
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hu]
  have hneg : (fun _ : Fin r ↦ -v) = fun i : Fin r ↦ (-1 : ℝ) • (fun _ : Fin r ↦ v) i := by
    ext i; simp
  rw [hneg, (iteratedFDeriv ℝ r u p).map_smul_univ]; simp

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Operator-norm bound for iterated Fréchet derivatives of `iteratedFDerivAlong` along vectors of
norm at most `1`. -/
theorem norm_iteratedFDeriv_along_le {u : EuclideanSpace ℝ (Fin 2) → ℂ} (m : ℕ)
    (vs : List (EuclideanSpace ℝ (Fin 2))) (hu : ContDiff ℝ ((m + vs.length : ℕ)) u)
    (hvs : ∀ v ∈ vs, ‖v‖ ≤ 1) (q : EuclideanSpace ℝ (Fin 2)) :
    ‖iteratedFDeriv ℝ m (TauCeti.iteratedFDerivAlong ℝ vs u) q‖ ≤
      ‖iteratedFDeriv ℝ (m + vs.length) u q‖ := by
  let r := vs.length
  let mVec : Fin r → EuclideanSpace ℝ (Fin 2) := vs.get
  let L : (EuclideanSpace ℝ (Fin 2) [×r]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin 2)) ℂ mVec
  have hL_norm : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound L zero_le_one fun M ↦ ?_
    rw [one_mul]
    have hprod : (∏ i : Fin r, ‖mVec i‖) ≤ 1 :=
      prod_le_one_of_nonneg Finset.univ (fun i ↦ ‖mVec i‖) (fun i _ ↦ norm_nonneg _)
        fun i _ ↦ hvs _ (List.get_mem vs i)
    exact (M.le_opNorm mVec).trans (mul_le_of_le_one_right (norm_nonneg M) hprod)
  have hu_r : ContDiff ℝ r u := hu.of_le (by exact_mod_cast Nat.le_add_left r m)
  have halong_eq : TauCeti.iteratedFDerivAlong ℝ vs u = L ∘ iteratedFDeriv ℝ r u := by
    funext y
    rw [← List.ofFn_get vs, TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hu_r mVec y]; rfl
  have hu_iter : ContDiff ℝ m (iteratedFDeriv ℝ r u) :=
    hu.iteratedFDeriv_right (by exact_mod_cast le_rfl)
  rw [halong_eq, L.iteratedFDeriv_comp_left hu_iter.contDiffAt le_rfl]
  set N := iteratedFDeriv ℝ m (iteratedFDeriv ℝ r u) q
  have hcomp_le : ‖L.compContinuousMultilinearMap N‖ ≤ ‖L‖ * ‖N‖ := by
    refine (L.compContinuousMultilinearMap N).opNorm_le_bound
      (mul_nonneg (norm_nonneg L) (norm_nonneg N)) fun w ↦ ?_
    exact (L.le_opNorm (N w)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (N.le_opNorm w) (norm_nonneg L))
  calc ‖L.compContinuousMultilinearMap N‖ ≤ ‖L‖ * ‖N‖ := hcomp_le
    _ ≤ 1 * ‖N‖ := mul_le_mul_of_nonneg_right hL_norm (norm_nonneg N)
    _ = ‖iteratedFDeriv ℝ (m + r) u q‖ := by
        rw [one_mul, TauCeti.norm_iteratedFDeriv_iteratedFDeriv]

private lemma norm_along_le {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (vs : List (EuclideanSpace ℝ (Fin 2))) (hu : ContDiff ℝ vs.length u)
    (hvs : ∀ v ∈ vs, ‖v‖ ≤ 1) (q : EuclideanSpace ℝ (Fin 2)) :
    ‖TauCeti.iteratedFDerivAlong ℝ vs u q‖ ≤ ‖iteratedFDeriv ℝ vs.length u q‖ := by
  have h := norm_iteratedFDeriv_along_le 0 vs (by rw [Nat.zero_add]; exact hu) hvs q
  rwa [Nat.zero_add, norm_iteratedFDeriv_zero] at h

/-- Forward directional Taylor remainder bound of order `n + 1` along a vector `v` with
`‖v‖ ≤ 1`. -/
theorem ray_taylor_bound {u : EuclideanSpace ℝ (Fin 2) → ℂ} (n : ℕ)
    (hu : ContDiff ℝ ((n + 1 : ℕ)) u) (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    {δ C : ℝ} (hδ : 0 < δ)
    (hC : ∀ t ∈ Set.Icc 0 δ, ‖iteratedFDeriv ℝ (n + 1) u (p + t • v)‖ ≤ C) :
    ‖u (p + δ • v) -
        ∑ r ∈ Finset.range (n + 1),
          (((r.factorial : ℝ)⁻¹ * δ ^ r) : ℝ) •
            TauCeti.iteratedFDerivAlong ℝ (List.replicate r v) u p‖ ≤
      C * δ ^ (n + 1) / (n.factorial : ℝ) := by
  let φ : ℝ → ℂ := fun s ↦ u (p + s • v)
  have hφ : ContDiff ℝ ((n + 1 : ℕ)) φ :=
    hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 δ) := uniqueDiffOn_Icc hδ
  have hbound : ∀ t ∈ Set.Icc 0 δ, ‖iteratedDerivWithin (n + 1) φ (Set.Icc 0 δ) t‖ ≤ C := by
    intro t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq hφ.contDiffAt ht,
      iteratedDeriv_ray_eq_along hu le_rfl p v t]
    have hrep : ∀ w ∈ List.replicate (n + 1) v, ‖w‖ ≤ 1 := by
      intro w hw; rw [List.mem_replicate.mp hw |>.2]; exact hv
    have hlen : (List.replicate (n + 1) v).length = n + 1 := List.length_replicate
    exact (norm_along_le (List.replicate (n + 1) v) (by rw [hlen]; exact hu) hrep
      (p + t • v)).trans (by rw [hlen]; exact hC t ht)
  have htay := taylor_mean_remainder_bound hφ.contDiffOn (right_mem_Icc.mpr hδ.le) hbound
  have heval : taylorWithinEval φ n (Set.Icc 0 δ) 0 δ =
      ∑ r ∈ Finset.range (n + 1),
        (((r.factorial : ℝ)⁻¹ * δ ^ r) : ℝ) •
          TauCeti.iteratedFDerivAlong ℝ (List.replicate r v) u p := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hr)
    rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv huniq
      (hφ.of_le (by exact_mod_cast hr_le)).contDiffAt (left_mem_Icc.mpr hδ.le),
      iteratedDeriv_ray_eq_along hu hr_le p v 0, zero_smul, add_zero]
  rwa [heval, sub_zero] at htay

/-- Backward directional Taylor remainder bound of order `n + 1` along `-v` with `‖v‖ ≤ 1`. -/
theorem ray_taylor_neg_bound {u : EuclideanSpace ℝ (Fin 2) → ℂ} (n : ℕ)
    (hu : ContDiff ℝ ((n + 1 : ℕ)) u) (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    {δ C : ℝ} (hδ : 0 < δ)
    (hC : ∀ t ∈ Set.Icc (-δ) 0, ‖iteratedFDeriv ℝ (n + 1) u (p + t • v)‖ ≤ C) :
    ‖u (p - δ • v) -
        ∑ r ∈ Finset.range (n + 1),
          (((r.factorial : ℝ)⁻¹ * (-δ) ^ r) : ℝ) •
            TauCeti.iteratedFDerivAlong ℝ (List.replicate r v) u p‖ ≤
      C * δ ^ (n + 1) / (n.factorial : ℝ) := by
  have hC' : ∀ t ∈ Set.Icc 0 δ, ‖iteratedFDeriv ℝ (n + 1) u (p + t • (-v))‖ ≤ C := by
    intro t ht
    rw [show p + t • (-v) = p + (-t) • v by rw [smul_neg, neg_smul]]
    exact hC (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := ray_taylor_bound n hu p (-v) (by simpa using hv) hδ hC'
  have hsum : (∑ r ∈ Finset.range (n + 1),
        (((r.factorial : ℝ)⁻¹ * δ ^ r) : ℝ) •
          TauCeti.iteratedFDerivAlong ℝ (List.replicate r (-v)) u p) =
      ∑ r ∈ Finset.range (n + 1),
        (((r.factorial : ℝ)⁻¹ * (-δ) ^ r) : ℝ) •
          TauCeti.iteratedFDerivAlong ℝ (List.replicate r v) u p := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ n + 1 := Nat.le_of_lt (Finset.mem_range.mp hr)
    rw [iteratedFDerivAlong_replicate_neg (hu.of_le (by exact_mod_cast hr_le)) v p, smul_smul]
    congr 1; rw [neg_eq_neg_one_mul δ, mul_pow]; ring
  rwa [show p + δ • (-v) = p - δ • v by rw [smul_neg, sub_eq_add_neg], hsum] at h

/-- Second-order bound `‖u(p + δ v) - 2 u(p) + u(p - δ v)‖ ≤ 2 C δ²` for a `C²` function. -/
theorem centeredDiff2_bound_two {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 2 u) (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    {δ C : ℝ} (hδ : 0 < δ)
    (hC : ∀ t ∈ Set.Icc (-δ) δ, ‖iteratedFDeriv ℝ 2 u (p + t • v)‖ ≤ C) :
    ‖u (p + δ • v) - 2 * u p + u (p - δ • v)‖ ≤ 2 * C * δ ^ 2 := by
  have hp := ray_taylor_bound 1 hu p v hv hδ fun t ht ↦ hC t ⟨by linarith [ht.1], ht.2⟩
  have hm := ray_taylor_neg_bound 1 hu p v hv hδ fun t ht ↦ hC t ⟨ht.1, by linarith [ht.2]⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    List.replicate, TauCeti.iteratedFDerivAlong_nil, Complex.real_smul] at hp hm
  let rp := u (p + δ • v) - (↑(((1 : ℕ) : ℝ)⁻¹ * δ ^ 0) * u p +
    ↑(((1 : ℕ) : ℝ)⁻¹ * δ ^ 1) * TauCeti.iteratedFDerivAlong ℝ [v] u p)
  let rm := u (p - δ • v) - (↑(((1 : ℕ) : ℝ)⁻¹ * (-δ) ^ 0) * u p +
    ↑(((1 : ℕ) : ℝ)⁻¹ * (-δ) ^ 1) * TauCeti.iteratedFDerivAlong ℝ [v] u p)
  have hdecomp : u (p + δ • v) - 2 * u p + u (p - δ • v) = rp + rm := by
    dsimp only [rp, rm]; push_cast; ring
  rw [hdecomp]
  calc ‖rp + rm‖ ≤ ‖rp‖ + ‖rm‖ := norm_add_le rp rm
    _ ≤ C * δ ^ 2 / ((1 : ℕ) : ℝ) + C * δ ^ 2 / ((1 : ℕ) : ℝ) := add_le_add hp hm
    _ = 2 * C * δ ^ 2 := by push_cast; ring

/-- Fourth-order remainder bound for the centered second difference of a `C⁴` function. -/
theorem centeredDiff2_bound_four {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 4 u) (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    {δ C : ℝ} (hδ : 0 < δ)
    (hC : ∀ t ∈ Set.Icc (-δ) δ, ‖iteratedFDeriv ℝ 4 u (p + t • v)‖ ≤ C) :
    ‖(u (p + δ • v) - 2 * u p + u (p - δ • v)) -
        (δ : ℂ) ^ 2 * TauCeti.iteratedFDerivAlong ℝ [v, v] u p‖ ≤ (C / 3) * δ ^ 4 := by
  have hp := ray_taylor_bound 3 hu p v hv hδ fun t ht ↦ hC t ⟨by linarith [ht.1], ht.2⟩
  have hm := ray_taylor_neg_bound 3 hu p v hv hδ fun t ht ↦ hC t ⟨ht.1, by linarith [ht.2]⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    List.replicate, TauCeti.iteratedFDerivAlong_nil, Complex.real_smul] at hp hm
  let rp := u (p + δ • v) - (↑(((1 : ℕ) : ℝ)⁻¹ * δ ^ 0) * u p +
    ↑(((1 : ℕ) : ℝ)⁻¹ * δ ^ 1) * TauCeti.iteratedFDerivAlong ℝ [v] u p +
    ↑(((2 : ℕ) : ℝ)⁻¹ * δ ^ 2) * TauCeti.iteratedFDerivAlong ℝ [v, v] u p +
    ↑(((6 : ℕ) : ℝ)⁻¹ * δ ^ 3) * TauCeti.iteratedFDerivAlong ℝ [v, v, v] u p)
  let rm := u (p - δ • v) - (↑(((1 : ℕ) : ℝ)⁻¹ * (-δ) ^ 0) * u p +
    ↑(((1 : ℕ) : ℝ)⁻¹ * (-δ) ^ 1) * TauCeti.iteratedFDerivAlong ℝ [v] u p +
    ↑(((2 : ℕ) : ℝ)⁻¹ * (-δ) ^ 2) * TauCeti.iteratedFDerivAlong ℝ [v, v] u p +
    ↑(((6 : ℕ) : ℝ)⁻¹ * (-δ) ^ 3) * TauCeti.iteratedFDerivAlong ℝ [v, v, v] u p)
  have hdecomp : (u (p + δ • v) - 2 * u p + u (p - δ • v)) -
        (δ : ℂ) ^ 2 * TauCeti.iteratedFDerivAlong ℝ [v, v] u p = rp + rm := by
    dsimp only [rp, rm]; push_cast; ring
  rw [hdecomp]
  calc ‖rp + rm‖ ≤ ‖rp‖ + ‖rm‖ := norm_add_le rp rm
    _ ≤ C * δ ^ 4 / ((6 : ℕ) : ℝ) + C * δ ^ 4 / ((6 : ℕ) : ℝ) := add_le_add hp hm
    _ = (C / 3) * δ ^ 4 := by push_cast; ring

private lemma centeredDiff2_bound_six {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 6 u) (p v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    {δ C : ℝ} (hδ : 0 < δ)
    (hC : ∀ t ∈ Set.Icc (-δ) δ, ‖iteratedFDeriv ℝ 6 u (p + t • v)‖ ≤ C) :
    ‖(u (p + δ • v) - 2 * u p + u (p - δ • v)) -
        ((δ : ℂ) ^ 2 * TauCeti.iteratedFDerivAlong ℝ [v, v] u p +
          ((δ : ℂ) ^ 4 / 12) * TauCeti.iteratedFDerivAlong ℝ [v, v, v, v] u p)‖ ≤
      (C / 60) * δ ^ 6 := by
  have hp := ray_taylor_bound 5 hu p v hv hδ fun t ht ↦ hC t ⟨by linarith [ht.1], ht.2⟩
  have hm := ray_taylor_neg_bound 5 hu p v hv hδ fun t ht ↦ hC t ⟨ht.1, by linarith [ht.2]⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    List.replicate, TauCeti.iteratedFDerivAlong_nil, Complex.real_smul] at hp hm
  let rp := u (p + δ • v) - (↑(((1 : ℕ) : ℝ)⁻¹ * δ ^ 0) * u p +
    ↑(((1 : ℕ) : ℝ)⁻¹ * δ ^ 1) * TauCeti.iteratedFDerivAlong ℝ [v] u p +
    ↑(((2 : ℕ) : ℝ)⁻¹ * δ ^ 2) * TauCeti.iteratedFDerivAlong ℝ [v, v] u p +
    ↑(((6 : ℕ) : ℝ)⁻¹ * δ ^ 3) * TauCeti.iteratedFDerivAlong ℝ [v, v, v] u p +
    ↑(((24 : ℕ) : ℝ)⁻¹ * δ ^ 4) * TauCeti.iteratedFDerivAlong ℝ [v, v, v, v] u p +
    ↑(((120 : ℕ) : ℝ)⁻¹ * δ ^ 5) * TauCeti.iteratedFDerivAlong ℝ [v, v, v, v, v] u p)
  let rm := u (p - δ • v) - (↑(((1 : ℕ) : ℝ)⁻¹ * (-δ) ^ 0) * u p +
    ↑(((1 : ℕ) : ℝ)⁻¹ * (-δ) ^ 1) * TauCeti.iteratedFDerivAlong ℝ [v] u p +
    ↑(((2 : ℕ) : ℝ)⁻¹ * (-δ) ^ 2) * TauCeti.iteratedFDerivAlong ℝ [v, v] u p +
    ↑(((6 : ℕ) : ℝ)⁻¹ * (-δ) ^ 3) * TauCeti.iteratedFDerivAlong ℝ [v, v, v] u p +
    ↑(((24 : ℕ) : ℝ)⁻¹ * (-δ) ^ 4) * TauCeti.iteratedFDerivAlong ℝ [v, v, v, v] u p +
    ↑(((120 : ℕ) : ℝ)⁻¹ * (-δ) ^ 5) * TauCeti.iteratedFDerivAlong ℝ [v, v, v, v, v] u p)
  have hdecomp : (u (p + δ • v) - 2 * u p + u (p - δ • v)) -
        ((δ : ℂ) ^ 2 * TauCeti.iteratedFDerivAlong ℝ [v, v] u p +
          ((δ : ℂ) ^ 4 / 12) * TauCeti.iteratedFDerivAlong ℝ [v, v, v, v] u p) = rp + rm := by
    dsimp only [rp, rm]; push_cast; ring
  rw [hdecomp]
  calc ‖rp + rm‖ ≤ ‖rp‖ + ‖rm‖ := norm_add_le rp rm
    _ ≤ C * δ ^ 6 / ((120 : ℕ) : ℝ) + C * δ ^ 6 / ((120 : ℕ) : ℝ) := add_le_add hp hm
    _ = (C / 60) * δ ^ 6 := by push_cast; ring

private lemma compact_1d_axis_bound {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 6 u) (p₀ v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1)
    {h M₆ : ℝ} (hh : 0 < h)
    (hC : ∀ t ∈ Set.Icc (-h) h, ‖iteratedFDeriv ℝ 6 u (p₀ + t • v)‖ ≤ M₆) :
    let u2 := TauCeti.iteratedFDerivAlong ℝ [v, v] u
    ‖(1 / (h : ℂ) ^ 2) * (u (p₀ + h • v) - 2 * u p₀ + u (p₀ - h • v)) - u2 p₀ -
        (1 / 12 : ℂ) * (u2 (p₀ + h • v) - 2 * u2 p₀ + u2 (p₀ - h • v))‖ ≤
      (2 / 45 : ℝ) * M₆ * h ^ 4 := by
  intro u2
  let u4 := TauCeti.iteratedFDerivAlong ℝ [v, v, v, v] u
  have hu2_cd : ContDiff ℝ 4 u2 := hu.iteratedFDerivAlong [v, v] (by norm_num)
  have hu2_2 : TauCeti.iteratedFDerivAlong ℝ [v, v] u2 p₀ = u4 p₀ := by
    rw [← TauCeti.iteratedFDerivAlong_append]; rfl
  have hb1 := centeredDiff2_bound_six (C := M₆) hu p₀ v hv hh hC
  have hb2 := centeredDiff2_bound_four (C := M₆) hu2_cd p₀ v hv hh fun t ht ↦
    (norm_iteratedFDeriv_along_le 4 [v, v] hu (by simp [hv]) (p₀ + t • v)).trans (hC t ht)
  rw [hu2_2] at hb2
  let e1 := (u (p₀ + h • v) - 2 * u p₀ + u (p₀ - h • v)) -
    ((h : ℂ) ^ 2 * u2 p₀ + ((h : ℂ) ^ 4 / 12) * u4 p₀)
  let e2 := (u2 (p₀ + h • v) - 2 * u2 p₀ + u2 (p₀ - h • v)) - (h : ℂ) ^ 2 * u4 p₀
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hid : (1 / (h : ℂ) ^ 2) * (u (p₀ + h • v) - 2 * u p₀ + u (p₀ - h • v)) - u2 p₀ -
        (1 / 12 : ℂ) * (u2 (p₀ + h • v) - 2 * u2 p₀ + u2 (p₀ - h • v)) =
      (1 / (h : ℂ) ^ 2) * e1 - (1 / 12 : ℂ) * e2 := by dsimp only [e1, e2]; field_simp; ring
  rw [hid]
  have hnorm_h2 : ‖(1 / (h : ℂ) ^ 2)‖ = h⁻¹ ^ 2 := by simp [abs_of_pos hh]
  calc ‖(1 / (h : ℂ) ^ 2) * e1 - (1 / 12 : ℂ) * e2‖
      ≤ ‖(1 / (h : ℂ) ^ 2) * e1‖ + ‖(1 / 12 : ℂ) * e2‖ := norm_sub_le _ _
    _ = h⁻¹ ^ 2 * ‖e1‖ + (1 / 12 : ℝ) * ‖e2‖ := by
        rw [norm_mul, norm_mul, hnorm_h2, show ‖(1 / 12 : ℂ)‖ = (1 / 12 : ℝ) by norm_num]
    _ ≤ h⁻¹ ^ 2 * ((M₆ / 60) * h ^ 6) + (1 / 12 : ℝ) * ((M₆ / 3) * h ^ 4) := by gcongr
    _ = (2 / 45 : ℝ) * M₆ * h ^ 4 := by have : h ≠ 0 := hh.ne'; field_simp; ring

private lemma compact_mixed_axis_bound {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 6 u) (p₀ v w : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {h M₆ : ℝ} (hh : 0 < h)
    (hC : ∀ a ∈ Set.Icc (-h) h, ∀ b ∈ Set.Icc (-h) h,
      ‖iteratedFDeriv ℝ 6 u (p₀ + a • v + b • w)‖ ≤ M₆) :
    let uw2 := TauCeti.iteratedFDerivAlong ℝ [w, w] u
    let g := fun q ↦ (1 / (h : ℂ) ^ 2) * (u (q + h • w) - 2 * u q + u (q - h • w)) - uw2 q
    ‖(1 / 12 : ℂ) * (g (p₀ + h • v) - 2 * g p₀ + g (p₀ - h • v))‖ ≤
      (7 / 360 : ℝ) * M₆ * h ^ 4 := by
  intro uw2 g
  let uw4 := TauCeti.iteratedFDerivAlong ℝ [w, w, w, w] u
  have huw4_cd : ContDiff ℝ 2 uw4 := hu.iteratedFDerivAlong [w, w, w, w] (by norm_num)
  let Rw : EuclideanSpace ℝ (Fin 2) → ℂ := fun q ↦ g q - ((h : ℂ) ^ 2 / 12) * uw4 q
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have hRw_bound : ∀ a ∈ Set.Icc (-h) h, ‖Rw (p₀ + a • v)‖ ≤ (M₆ / 60) * h ^ 4 := by
    intro a ha
    have hb := centeredDiff2_bound_six (C := M₆) hu (p₀ + a • v) w hw hh fun b hb ↦ hC a ha b hb
    let ew := (u (p₀ + a • v + h • w) - 2 * u (p₀ + a • v) + u (p₀ + a • v - h • w)) -
      ((h : ℂ) ^ 2 * uw2 (p₀ + a • v) + ((h : ℂ) ^ 4 / 12) * uw4 (p₀ + a • v))
    have hid : Rw (p₀ + a • v) = (1 / (h : ℂ) ^ 2) * ew := by
      dsimp only [Rw, g, ew]; field_simp; ring
    rw [hid, norm_mul, show ‖(1 / (h : ℂ) ^ 2)‖ = h⁻¹ ^ 2 by simp [abs_of_pos hh]]
    calc h⁻¹ ^ 2 * ‖ew‖ ≤ h⁻¹ ^ 2 * ((M₆ / 60) * h ^ 6) := by gcongr
      _ = (M₆ / 60) * h ^ 4 := by have : h ≠ 0 := hh.ne'; field_simp
  have hδv_uw4 : ‖uw4 (p₀ + h • v) - 2 * uw4 p₀ + uw4 (p₀ - h • v)‖ ≤ 2 * M₆ * h ^ 2 := by
    refine centeredDiff2_bound_two (C := M₆) huw4_cd p₀ v hv hh fun a ha ↦ ?_
    refine (norm_iteratedFDeriv_along_le 2 [w, w, w, w] hu (by simp [hw]) (p₀ + a • v)).trans ?_
    simpa using hC a ha 0 ⟨by linarith, hh.le⟩
  let rSum := Rw (p₀ + h • v) - 2 * Rw p₀ + Rw (p₀ - h • v)
  have hid : g (p₀ + h • v) - 2 * g p₀ + g (p₀ - h • v) =
      ((h : ℂ) ^ 2 / 12) * (uw4 (p₀ + h • v) - 2 * uw4 p₀ + uw4 (p₀ - h • v)) + rSum := by
    dsimp only [Rw, rSum]; ring
  have hRw_p := hRw_bound h ⟨by linarith, le_rfl⟩
  have hRw_0 : ‖Rw p₀‖ ≤ (M₆ / 60) * h ^ 4 := by simpa using hRw_bound 0 ⟨by linarith, hh.le⟩
  have hRw_m : ‖Rw (p₀ - h • v)‖ ≤ (M₆ / 60) * h ^ 4 := by
    simpa [sub_eq_add_neg, neg_smul] using hRw_bound (-h) ⟨le_rfl, by linarith⟩
  have hRw_tri : ‖rSum‖ ≤ 4 * ((M₆ / 60) * h ^ 4) := by
    dsimp only [rSum]
    calc ‖Rw (p₀ + h • v) - 2 * Rw p₀ + Rw (p₀ - h • v)‖
        ≤ ‖Rw (p₀ + h • v) - 2 * Rw p₀‖ + ‖Rw (p₀ - h • v)‖ := norm_add_le _ _
      _ ≤ ‖Rw (p₀ + h • v)‖ + ‖(2 : ℂ) * Rw p₀‖ + ‖Rw (p₀ - h • v)‖ := by
          gcongr; exact norm_sub_le _ _
      _ = ‖Rw (p₀ + h • v)‖ + 2 * ‖Rw p₀‖ + ‖Rw (p₀ - h • v)‖ := by
          rw [norm_mul, Complex.norm_ofNat]
      _ ≤ (M₆ / 60) * h ^ 4 + 2 * ((M₆ / 60) * h ^ 4) + (M₆ / 60) * h ^ 4 := by gcongr
      _ = 4 * ((M₆ / 60) * h ^ 4) := by ring
  rw [hid, norm_mul, show ‖(1 / 12 : ℂ)‖ = (1 / 12 : ℝ) by norm_num]
  let d4 := uw4 (p₀ + h • v) - 2 * uw4 p₀ + uw4 (p₀ - h • v)
  have hnorm_h12 : ‖((h : ℂ) ^ 2 / 12)‖ = h ^ 2 / 12 := by simp [abs_of_pos hh]
  calc (1 / 12 : ℝ) * ‖((h : ℂ) ^ 2 / 12) * d4 + rSum‖
      ≤ (1 / 12 : ℝ) * (‖((h : ℂ) ^ 2 / 12) * d4‖ + ‖rSum‖) := by gcongr; exact norm_add_le _ _
    _ = (1 / 12 : ℝ) * ((h ^ 2 / 12) * ‖d4‖ + ‖rSum‖) := by rw [norm_mul, hnorm_h12]
    _ ≤ (1 / 12 : ℝ) * ((h ^ 2 / 12) * (2 * M₆ * h ^ 2) + 4 * ((M₆ / 60) * h ^ 4)) := by gcongr
    _ = (7 / 360 : ℝ) * M₆ * h ^ 4 := by ring

/-- **Explicit sixth-derivative Taylor remainder bound for the fourth-order compact Helmholtz
scheme**: for any `C⁶` function `u`, wavenumber `k : ℂ`, step size `h > 0`, and grid node `(m, n)`,
if `‖D⁶ u(q)‖ ≤ M₆` on the `[x_m - h, x_m + h] × [y_n - h, y_n + h]` stencil cell, then the
truncation residual between `compactHelmholtzStencilZ` and `compactHelmholtzRHSZ` applied to
`f = Δ u + k² u` is bounded by `(23 / 180) * M₆ * h ^ 4`. -/
theorem compactHelmholtz_truncation_bound {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 6 u) (k : ℂ) (x₀ y₀ : ℝ) {h M₆ : ℝ} (hh : 0 < h) (m n : ℤ)
    (hM : ∀ q : EuclideanSpace ℝ (Fin 2),
      |q 0 - (x₀ + (m : ℝ) * h)| ≤ h → |q 1 - (y₀ + (n : ℝ) * h)| ≤ h →
        ‖iteratedFDeriv ℝ 6 u q‖ ≤ M₆) :
    let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun q ↦ Δ u q + k ^ 2 * u q
    ‖compactHelmholtzStencilZ h k (sampleZ x₀ y₀ h u) (m, n) -
        compactHelmholtzRHSZ (sampleZ x₀ y₀ h f) (m, n)‖ ≤
      (23 / 180 : ℝ) * M₆ * h ^ 4 := by
  intro f
  let p₀ := gridPoint2D x₀ y₀ h m n
  have hcell : ∀ a b : ℝ, |a| ≤ h → |b| ≤ h →
      ‖iteratedFDeriv ℝ 6 u (p₀ + a • e0Vec + b • e1Vec)‖ ≤ M₆ := fun a b ha hb ↦
    hM _ (by simp [p₀, e0Vec, e1Vec, ha]) (by simp [p₀, e1Vec, e0Vec, hb])
  have hh_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  let δx (w : EuclideanSpace ℝ (Fin 2) → ℂ) (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
    w (q + h • e0Vec) - 2 * w q + w (q - h • e0Vec)
  let δy (w : EuclideanSpace ℝ (Fin 2) → ℂ) (q : EuclideanSpace ℝ (Fin 2)) : ℂ :=
    w (q + h • e1Vec) - 2 * w q + w (q - h • e1Vec)
  let uxx := TauCeti.iteratedFDerivAlong ℝ [e0Vec, e0Vec] u
  let uyy := TauCeti.iteratedFDerivAlong ℝ [e1Vec, e1Vec] u
  have hf_eq : ∀ q, f q = uxx q + uyy q + k ^ 2 * u q := fun q ↦ by
    dsimp only [f, uxx, uyy]; rw [laplacian_eq_along_two (hu.of_le (by norm_num)) q]
  let t1 := (1 / (h : ℂ) ^ 2) * δx u p₀ - uxx p₀ - (1 / 12 : ℂ) * δx uxx p₀
  let t2 := (1 / (h : ℂ) ^ 2) * δy u p₀ - uyy p₀ - (1 / 12 : ℂ) * δy uyy p₀
  let t3 := (1 / 12 : ℂ) * δx (fun q ↦ (1 / (h : ℂ) ^ 2) * δy u q - uyy q) p₀
  let t4 := (1 / 12 : ℂ) * δy (fun q ↦ (1 / (h : ℂ) ^ 2) * δx u q - uxx q) p₀
  have hres_eq :
      compactHelmholtzStencilZ h k (sampleZ x₀ y₀ h u) (m, n) -
        compactHelmholtzRHSZ (sampleZ x₀ y₀ h f) (m, n) = t1 + t2 + t3 + t4 := by
    have hs10 : ∀ w, sampleZ x₀ y₀ h w (m + 1, n) = w (p₀ + h • e0Vec) := fun w ↦ by
      simpa using congrArg w (gridPoint2D_int_shift x₀ y₀ h m n 1 0)
    have hs_10 : ∀ w, sampleZ x₀ y₀ h w (m - 1, n) = w (p₀ - h • e0Vec) := fun w ↦ by
      simpa [sub_eq_add_neg] using congrArg w (gridPoint2D_int_shift x₀ y₀ h m n (-1) 0)
    have hs01 : ∀ w, sampleZ x₀ y₀ h w (m, n + 1) = w (p₀ + h • e1Vec) := fun w ↦ by
      simpa using congrArg w (gridPoint2D_int_shift x₀ y₀ h m n 0 1)
    have hs0_1 : ∀ w, sampleZ x₀ y₀ h w (m, n - 1) = w (p₀ - h • e1Vec) := fun w ↦ by
      simpa [sub_eq_add_neg] using congrArg w (gridPoint2D_int_shift x₀ y₀ h m n 0 (-1))
    have hs11 : ∀ w, sampleZ x₀ y₀ h w (m + 1, n + 1) =
        w (p₀ + h • e0Vec + h • e1Vec) := fun w ↦ by
      simpa using congrArg w (gridPoint2D_int_shift x₀ y₀ h m n 1 1)
    have hs_11 : ∀ w, sampleZ x₀ y₀ h w (m - 1, n + 1) =
        w (p₀ - h • e0Vec + h • e1Vec) := fun w ↦ by
      simpa [sub_eq_add_neg] using congrArg w (gridPoint2D_int_shift x₀ y₀ h m n (-1) 1)
    have hs1_1 : ∀ w, sampleZ x₀ y₀ h w (m + 1, n - 1) =
        w (p₀ + h • e0Vec - h • e1Vec) := fun w ↦ by
      simpa [sub_eq_add_neg] using congrArg w (gridPoint2D_int_shift x₀ y₀ h m n 1 (-1))
    have hs_1_1 : ∀ w, sampleZ x₀ y₀ h w (m - 1, n - 1) =
        w (p₀ - h • e0Vec - h • e1Vec) := fun w ↦ by
      simpa [sub_eq_add_neg] using congrArg w (gridPoint2D_int_shift x₀ y₀ h m n (-1) (-1))
    have hs00 : ∀ w, sampleZ x₀ y₀ h w (m, n) = w p₀ := fun _ ↦ rfl
    rw [compactHelmholtzStencilZ_def, compactHelmholtzRHSZ_def]
    dsimp only [t1, t2, t3, t4, δx, δy]
    simp only [hs10, hs_10, hs01, hs0_1, hs11, hs_11, hs1_1, hs_1_1, hs00, hf_eq]
    rw [show p₀ + h • e0Vec + h • e1Vec = p₀ + h • e1Vec + h • e0Vec by abel,
      show p₀ - h • e0Vec + h • e1Vec = p₀ + h • e1Vec - h • e0Vec by abel,
      show p₀ + h • e0Vec - h • e1Vec = p₀ - h • e1Vec + h • e0Vec by abel,
      show p₀ - h • e0Vec - h • e1Vec = p₀ - h • e1Vec - h • e0Vec by abel]
    field_simp; ring
  have hpart1 : ‖t1‖ ≤ (2 / 45 : ℝ) * M₆ * h ^ 4 :=
    compact_1d_axis_bound hu p₀ e0Vec norm_e0Vec.le hh fun t ht ↦ by
      simpa using hcell t 0 (abs_le.mpr ht) (by simp [hh.le])
  have hpart2 : ‖t2‖ ≤ (2 / 45 : ℝ) * M₆ * h ^ 4 :=
    compact_1d_axis_bound hu p₀ e1Vec norm_e1Vec.le hh fun t ht ↦ by
      simpa using hcell 0 t (by simp [hh.le]) (abs_le.mpr ht)
  have hpart3 : ‖t3‖ ≤ (7 / 360 : ℝ) * M₆ * h ^ 4 :=
    compact_mixed_axis_bound hu p₀ e0Vec e1Vec norm_e0Vec.le norm_e1Vec.le hh fun a ha b hb ↦
      hcell a b (abs_le.mpr ha) (abs_le.mpr hb)
  have hpart4 : ‖t4‖ ≤ (7 / 360 : ℝ) * M₆ * h ^ 4 :=
    compact_mixed_axis_bound hu p₀ e1Vec e0Vec norm_e1Vec.le norm_e0Vec.le hh fun b hb a ha ↦ by
      rw [show p₀ + b • e1Vec + a • e0Vec = p₀ + a • e0Vec + b • e1Vec by abel]
      exact hcell a b (abs_le.mpr ha) (abs_le.mpr hb)
  change ‖compactHelmholtzStencilZ h k (sampleZ x₀ y₀ h u) (m, n) -
      compactHelmholtzRHSZ (sampleZ x₀ y₀ h f) (m, n)‖ ≤ _
  rw [hres_eq]
  calc ‖t1 + t2 + t3 + t4‖
      ≤ ‖t1 + t2 + t3‖ + ‖t4‖ := norm_add_le _ _
    _ ≤ ‖t1 + t2‖ + ‖t3‖ + ‖t4‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (2 / 45 : ℝ) * M₆ * h ^ 4 + (2 / 45 : ℝ) * M₆ * h ^ 4 +
          (7 / 360 : ℝ) * M₆ * h ^ 4 + (7 / 360 : ℝ) * M₆ * h ^ 4 :=
        add_le_add (add_le_add (add_le_add hpart1 hpart2) hpart3) hpart4
    _ = (23 / 180 : ℝ) * M₆ * h ^ 4 := by ring

/-- **Fourth-Order Compact Truncation Consistency Theorem**: for any `C⁶` function
`u : EuclideanSpace ℝ (Fin 2) → ℂ`, wavenumber `k : ℂ`, origin `(x₀, y₀)`, and integer grid node
`(m, n)`, with `f p = Δ u p + k² u p`, the truncation residual of the compact nine-node Helmholtz
scheme is $\mathcal{O}(h^4)$ as $h \to 0^+$. -/
theorem compactHelmholtz_truncation_isBigO {u : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : ContDiff ℝ 6 u) (k : ℂ) (x₀ y₀ : ℝ) (m n : ℤ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun q ↦ Δ u q + k ^ 2 * u q
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0))
      (fun h : ℝ ↦
        compactHelmholtzStencilZ h k (sampleZ x₀ y₀ h u) (m, n) -
          compactHelmholtzRHSZ (sampleZ x₀ y₀ h f) (m, n))
      (fun h : ℝ ↦ h ^ 4) := by
  intro f
  let pBase := gridPoint2D x₀ y₀ 0 0 0
  let R : ℝ := |(m : ℝ)| + |(n : ℝ)| + 2
  have hcont : Continuous (fun q ↦ ‖iteratedFDeriv ℝ 6 u q‖) :=
    (hu.continuous_iteratedFDeriv (by norm_num)).norm
  obtain ⟨M₆, hM₆⟩ :=
    (isCompact_closedBall pBase R).exists_bound_of_continuousOn hcont.continuousOn
  refine Asymptotics.IsBigO.of_bound ((23 / 180 : ℝ) * |M₆|) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h ⟨hh_pos, hh_le⟩
  have hbound := compactHelmholtz_truncation_bound hu k x₀ y₀ hh_pos m n
    (M₆ := |M₆|) fun q hq0 hq1 ↦ by
      have hmem : q ∈ Metric.closedBall pBase R := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hd0 : |q 0 - pBase 0| ≤ |(m : ℝ)| + 1 := by
          have hp0 : pBase 0 = x₀ := by simp [pBase]
          have h1 : |q 0 - x₀| ≤ |q 0 - (x₀ + (m : ℝ) * h)| + |(m : ℝ) * h| := by
            rw [show q 0 - x₀ = (q 0 - (x₀ + (m : ℝ) * h)) + (m : ℝ) * h by ring]
            exact abs_add_le _ _
          have h2 : |(m : ℝ) * h| ≤ |(m : ℝ)| * 1 := by
            rw [abs_mul, abs_of_pos hh_pos]; exact mul_le_mul_of_nonneg_left hh_le (abs_nonneg _)
          rw [hp0]; linarith
        have hd1 : |q 1 - pBase 1| ≤ |(n : ℝ)| + 1 := by
          have hp1 : pBase 1 = y₀ := by simp [pBase]
          have h1 : |q 1 - y₀| ≤ |q 1 - (y₀ + (n : ℝ) * h)| + |(n : ℝ) * h| := by
            rw [show q 1 - y₀ = (q 1 - (y₀ + (n : ℝ) * h)) + (n : ℝ) * h by ring]
            exact abs_add_le _ _
          have h2 : |(n : ℝ) * h| ≤ |(n : ℝ)| * 1 := by
            rw [abs_mul, abs_of_pos hh_pos]; exact mul_le_mul_of_nonneg_left hh_le (abs_nonneg _)
          rw [hp1]; linarith
        have hdecomp : q - pBase = (q 0 - pBase 0) • e0Vec + (q 1 - pBase 1) • e1Vec := by
          ext i; fin_cases i <;> simp
        rw [hdecomp]
        calc ‖(q 0 - pBase 0) • e0Vec + (q 1 - pBase 1) • e1Vec‖
            ≤ ‖(q 0 - pBase 0) • e0Vec‖ + ‖(q 1 - pBase 1) • e1Vec‖ := norm_add_le _ _
          _ = |q 0 - pBase 0| + |q 1 - pBase 1| := by simp [norm_smul]
          _ ≤ R := by dsimp [R]; linarith
      simpa only [Real.norm_eq_abs, abs_norm] using (hM₆ q hmem).trans (le_abs_self M₆)
  simpa only [Real.norm_eq_abs, abs_pow, abs_of_pos hh_pos, mul_assoc] using hbound

/-! ### 2. Discrete Auxiliary Problem Sommerfeld Boundary Stencils -/

/-- Horizontal half-node average $u_{m - 1/2, n} = (u_{m, n} + u_{m - 1, n}) / 2$ on `ℤ × ℤ`. -/
noncomputable def halfNodeAvgXZ (u : ℤ × ℤ → ℂ) (m n : ℤ) : ℂ :=
  (u (m, n) + u (m - 1, n)) / 2

theorem halfNodeAvgXZ_def (u : ℤ × ℤ → ℂ) (m n : ℤ) :
    halfNodeAvgXZ u m n = (u (m, n) + u (m - 1, n)) / 2 :=
  by rfl

/-- Horizontal half-node average $u_{m + 1/2, n} = (u_{m + 1, n} + u_{m, n}) / 2$ on a finite grid
`Fin (M + 2) × Fin (N + 2)`. -/
noncomputable def halfNodeAvgX {M N : ℕ} (u : Fin (M + 2) × Fin (N + 2) → ℂ)
    (m : Fin (M + 1)) (n : Fin (N + 2)) : ℂ :=
  (u (m.succ, n) + u (m.castSucc, n)) / 2

theorem halfNodeAvgX_def {M N : ℕ} (u : Fin (M + 2) × Fin (N + 2) → ℂ)
    (m : Fin (M + 1)) (n : Fin (N + 2)) :
    halfNodeAvgX u m n = (u (m.succ, n) + u (m.castSucc, n)) / 2 :=
  by rfl

@[simp]
theorem halfNodeAvgXZ_extendGridZ {M N : ℕ} (u : Fin (M + 2) × Fin (N + 2) → ℂ)
    (m : Fin (M + 1)) (n : Fin (N + 2)) :
    halfNodeAvgXZ (extendGridZ u) ((m.1 : ℤ) + 1) (n.1 : ℤ) = halfNodeAvgX u m n := by
  have hm1 : ((m.1 : ℤ) + 1) = ((m.succ.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  have hm0 : ((m.1 : ℤ) + 1 - 1) = ((m.castSucc.1 : ℕ) : ℤ) := by simp
  rw [halfNodeAvgXZ_def, halfNodeAvgX_def, hm0, hm1, extendGridZ_coe, extendGridZ_coe]

/-- Verbatim right-boundary Sommerfeld stencil on `ℤ × ℤ` as printed in the source preprint
(with $(u_{m,n} - u_{m-1,n})/h$ inside $+i k (\cdots)$ and weights $-1/(6h)$, $-k^2 h / 24$,
$1/2$). -/
noncomputable def printedSommerfeldRightZ (h : ℝ) (k : ℂ) (u : ℤ × ℤ → ℂ) (m n : ℤ) : ℂ :=
  ((u (m, n) - u (m - 1, n)) / (h : ℂ) -
      (1 / (6 * (h : ℂ))) *
        (u (m, n + 1) - u (m - 1, n + 1) + u (m, n - 1) - u (m - 1, n - 1) -
          2 * (u (m, n) - u (m - 1, n))) -
      (k ^ 2 * (h : ℂ) / 24) * (u (m, n) - u (m - 1, n))) +
    Complex.I * k *
      ((u (m, n) - u (m - 1, n)) / (h : ℂ) +
        ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgXZ u m n +
        (halfNodeAvgXZ u m (n + 1) - 2 * halfNodeAvgXZ u m n + halfNodeAvgXZ u m (n - 1)) / 2)

theorem printedSommerfeldRightZ_def (h : ℝ) (k : ℂ) (u : ℤ × ℤ → ℂ) (m n : ℤ) :
    printedSommerfeldRightZ h k u m n =
      ((u (m, n) - u (m - 1, n)) / (h : ℂ) -
          (1 / (6 * (h : ℂ))) *
            (u (m, n + 1) - u (m - 1, n + 1) + u (m, n - 1) - u (m - 1, n - 1) -
              2 * (u (m, n) - u (m - 1, n))) -
          (k ^ 2 * (h : ℂ) / 24) * (u (m, n) - u (m - 1, n))) +
        Complex.I * k *
          ((u (m, n) - u (m - 1, n)) / (h : ℂ) +
            ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgXZ u m n +
            (halfNodeAvgXZ u m (n + 1) - 2 * halfNodeAvgXZ u m n +
              halfNodeAvgXZ u m (n - 1)) / 2) :=
  by rfl

/-- Verbatim left-boundary Sommerfeld stencil on `ℤ × ℤ` as printed in the source preprint. -/
noncomputable def printedSommerfeldLeftZ (h : ℝ) (k : ℂ) (u : ℤ × ℤ → ℂ) (m n : ℤ) : ℂ :=
  ((u (m, n) - u (m - 1, n)) / (h : ℂ) -
      (1 / (6 * (h : ℂ))) *
        (u (m, n + 1) - u (m - 1, n + 1) + u (m, n - 1) - u (m - 1, n - 1) -
          2 * (u (m, n) - u (m - 1, n))) -
      (k ^ 2 * (h : ℂ) / 24) * (u (m, n) - u (m - 1, n))) -
    Complex.I * k *
      ((u (m, n) - u (m - 1, n)) / (h : ℂ) +
        ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgXZ u m n +
        (halfNodeAvgXZ u m (n + 1) - 2 * halfNodeAvgXZ u m n + halfNodeAvgXZ u m (n - 1)) / 2)

theorem printedSommerfeldLeftZ_def (h : ℝ) (k : ℂ) (u : ℤ × ℤ → ℂ) (m n : ℤ) :
    printedSommerfeldLeftZ h k u m n =
      ((u (m, n) - u (m - 1, n)) / (h : ℂ) -
          (1 / (6 * (h : ℂ))) *
            (u (m, n + 1) - u (m - 1, n + 1) + u (m, n - 1) - u (m - 1, n - 1) -
              2 * (u (m, n) - u (m - 1, n))) -
          (k ^ 2 * (h : ℂ) / 24) * (u (m, n) - u (m - 1, n))) -
        Complex.I * k *
          ((u (m, n) - u (m - 1, n)) / (h : ℂ) +
            ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgXZ u m n +
            (halfNodeAvgXZ u m (n + 1) - 2 * halfNodeAvgXZ u m n +
              halfNodeAvgXZ u m (n - 1)) / 2) :=
  by rfl

/-- Verbatim printed right-boundary Sommerfeld operator on `Fin (M + 2) × Fin (N + 2)` at interior
vertical index `n : Fin N`. -/
noncomputable def printedSommerfeldRight {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (n : Fin N) : ℂ :=
  printedSommerfeldRightZ h k (extendGridZ u) ((M : ℤ) + 1) ((n.1 : ℤ) + 1)

theorem printedSommerfeldRight_def {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (n : Fin N) :
    printedSommerfeldRight h k u n =
      printedSommerfeldRightZ h k (extendGridZ u) ((M : ℤ) + 1) ((n.1 : ℤ) + 1) :=
  by rfl

/-- Verbatim printed left-boundary Sommerfeld operator on `Fin (M + 2) × Fin (N + 2)` at interior
vertical index `n : Fin N`. -/
noncomputable def printedSommerfeldLeft {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (n : Fin N) : ℂ :=
  printedSommerfeldLeftZ h k (extendGridZ u) 1 ((n.1 : ℤ) + 1)

theorem printedSommerfeldLeft_def {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (n : Fin N) :
    printedSommerfeldLeft h k u n =
      printedSommerfeldLeftZ h k (extendGridZ u) 1 ((n.1 : ℤ) + 1) :=
  by rfl

/-- Sharp fourth-order Britt--Tsynkov--Turkel right-boundary Sommerfeld discretization at half-node
`x_{m - 1/2}` on `ℤ × ℤ`. -/
noncomputable def sommerfeldRight4Z (h : ℝ) (k : ℂ) (u : ℤ × ℤ → ℂ) (m n : ℤ) : ℂ :=
  ((u (m, n) - u (m - 1, n)) / (h : ℂ) +
      (1 / (24 * (h : ℂ))) *
        (u (m, n + 1) - u (m - 1, n + 1) + u (m, n - 1) - u (m - 1, n - 1) -
          2 * (u (m, n) - u (m - 1, n))) +
      (k ^ 2 * (h : ℂ) / 24) * (u (m, n) - u (m - 1, n))) +
    Complex.I * k *
      (halfNodeAvgXZ u m n +
        ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgXZ u m n +
        (1 / 8 : ℂ) *
          (halfNodeAvgXZ u m (n + 1) - 2 * halfNodeAvgXZ u m n + halfNodeAvgXZ u m (n - 1)))

theorem sommerfeldRight4Z_def (h : ℝ) (k : ℂ) (u : ℤ × ℤ → ℂ) (m n : ℤ) :
    sommerfeldRight4Z h k u m n =
      ((u (m, n) - u (m - 1, n)) / (h : ℂ) +
          (1 / (24 * (h : ℂ))) *
            (u (m, n + 1) - u (m - 1, n + 1) + u (m, n - 1) - u (m - 1, n - 1) -
              2 * (u (m, n) - u (m - 1, n))) +
          (k ^ 2 * (h : ℂ) / 24) * (u (m, n) - u (m - 1, n))) +
        Complex.I * k *
          (halfNodeAvgXZ u m n +
            ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgXZ u m n +
            (1 / 8 : ℂ) *
              (halfNodeAvgXZ u m (n + 1) - 2 * halfNodeAvgXZ u m n +
                halfNodeAvgXZ u m (n - 1))) :=
  by rfl

/-- Sharp fourth-order Britt--Tsynkov--Turkel left-boundary Sommerfeld discretization at half-node
`x_{m - 1/2}` on `ℤ × ℤ`. -/
noncomputable def sommerfeldLeft4Z (h : ℝ) (k : ℂ) (u : ℤ × ℤ → ℂ) (m n : ℤ) : ℂ :=
  ((u (m, n) - u (m - 1, n)) / (h : ℂ) +
      (1 / (24 * (h : ℂ))) *
        (u (m, n + 1) - u (m - 1, n + 1) + u (m, n - 1) - u (m - 1, n - 1) -
          2 * (u (m, n) - u (m - 1, n))) +
      (k ^ 2 * (h : ℂ) / 24) * (u (m, n) - u (m - 1, n))) -
    Complex.I * k *
      (halfNodeAvgXZ u m n +
        ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgXZ u m n +
        (1 / 8 : ℂ) *
          (halfNodeAvgXZ u m (n + 1) - 2 * halfNodeAvgXZ u m n + halfNodeAvgXZ u m (n - 1)))

theorem sommerfeldLeft4Z_def (h : ℝ) (k : ℂ) (u : ℤ × ℤ → ℂ) (m n : ℤ) :
    sommerfeldLeft4Z h k u m n =
      ((u (m, n) - u (m - 1, n)) / (h : ℂ) +
          (1 / (24 * (h : ℂ))) *
            (u (m, n + 1) - u (m - 1, n + 1) + u (m, n - 1) - u (m - 1, n - 1) -
              2 * (u (m, n) - u (m - 1, n))) +
          (k ^ 2 * (h : ℂ) / 24) * (u (m, n) - u (m - 1, n))) -
        Complex.I * k *
          (halfNodeAvgXZ u m n +
            ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgXZ u m n +
            (1 / 8 : ℂ) *
              (halfNodeAvgXZ u m (n + 1) - 2 * halfNodeAvgXZ u m n +
                halfNodeAvgXZ u m (n - 1))) :=
  by rfl

/-- Fourth-order right-boundary Sommerfeld operator on `Fin (M + 2) × Fin (N + 2)` at interior
vertical node `n : Fin N` (coupling columns `M` and `M + 1`). -/
noncomputable def sommerfeldRight4 {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) : Fin N → ℂ :=
  fun n ↦
    let m0 : Fin (M + 2) := (Fin.last M).castSucc
    let m1 : Fin (M + 2) := Fin.last (M + 1)
    let mH : Fin (M + 1) := Fin.last M
    let nB : Fin (N + 2) := n.castSucc.castSucc
    let nC : Fin (N + 2) := n.succ.castSucc
    let nT : Fin (N + 2) := n.succ.succ
    ((u (m1, nC) - u (m0, nC)) / (h : ℂ) +
        (1 / (24 * (h : ℂ))) *
          (u (m1, nT) - u (m0, nT) + u (m1, nB) - u (m0, nB) - 2 * (u (m1, nC) - u (m0, nC))) +
        (k ^ 2 * (h : ℂ) / 24) * (u (m1, nC) - u (m0, nC))) +
      Complex.I * k *
        (halfNodeAvgX u mH nC + ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgX u mH nC +
          (1 / 8 : ℂ) *
            (halfNodeAvgX u mH nT - 2 * halfNodeAvgX u mH nC + halfNodeAvgX u mH nB))

theorem sommerfeldRight4_def {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (n : Fin N) :
    sommerfeldRight4 h k u n =
      ((u (Fin.last (M + 1), n.succ.castSucc) - u ((Fin.last M).castSucc, n.succ.castSucc)) /
            (h : ℂ) +
          (1 / (24 * (h : ℂ))) *
            (u (Fin.last (M + 1), n.succ.succ) - u ((Fin.last M).castSucc, n.succ.succ) +
              u (Fin.last (M + 1), n.castSucc.castSucc) -
              u ((Fin.last M).castSucc, n.castSucc.castSucc) -
              2 * (u (Fin.last (M + 1), n.succ.castSucc) -
                u ((Fin.last M).castSucc, n.succ.castSucc))) +
          (k ^ 2 * (h : ℂ) / 24) *
            (u (Fin.last (M + 1), n.succ.castSucc) -
              u ((Fin.last M).castSucc, n.succ.castSucc))) +
        Complex.I * k *
          (halfNodeAvgX u (Fin.last M) n.succ.castSucc +
            ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgX u (Fin.last M) n.succ.castSucc +
            (1 / 8 : ℂ) *
              (halfNodeAvgX u (Fin.last M) n.succ.succ -
                2 * halfNodeAvgX u (Fin.last M) n.succ.castSucc +
                halfNodeAvgX u (Fin.last M) n.castSucc.castSucc)) :=
  by rfl

/-- Fourth-order left-boundary Sommerfeld operator on `Fin (M + 2) × Fin (N + 2)` at interior
vertical node `n : Fin N` (coupling columns `0` and `1`). -/
noncomputable def sommerfeldLeft4 {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) : Fin N → ℂ :=
  fun n ↦
    let m0 : Fin (M + 2) := 0
    let m1 : Fin (M + 2) := Fin.succ 0
    let mH : Fin (M + 1) := 0
    let nB : Fin (N + 2) := n.castSucc.castSucc
    let nC : Fin (N + 2) := n.succ.castSucc
    let nT : Fin (N + 2) := n.succ.succ
    ((u (m1, nC) - u (m0, nC)) / (h : ℂ) +
        (1 / (24 * (h : ℂ))) *
          (u (m1, nT) - u (m0, nT) + u (m1, nB) - u (m0, nB) - 2 * (u (m1, nC) - u (m0, nC))) +
        (k ^ 2 * (h : ℂ) / 24) * (u (m1, nC) - u (m0, nC))) -
      Complex.I * k *
        (halfNodeAvgX u mH nC + ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgX u mH nC +
          (1 / 8 : ℂ) *
            (halfNodeAvgX u mH nT - 2 * halfNodeAvgX u mH nC + halfNodeAvgX u mH nB))

theorem sommerfeldLeft4_def {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (n : Fin N) :
    sommerfeldLeft4 h k u n =
      ((u (Fin.succ 0, n.succ.castSucc) - u (0, n.succ.castSucc)) / (h : ℂ) +
          (1 / (24 * (h : ℂ))) *
            (u (Fin.succ 0, n.succ.succ) - u (0, n.succ.succ) +
              u (Fin.succ 0, n.castSucc.castSucc) - u (0, n.castSucc.castSucc) -
              2 * (u (Fin.succ 0, n.succ.castSucc) - u (0, n.succ.castSucc))) +
          (k ^ 2 * (h : ℂ) / 24) * (u (Fin.succ 0, n.succ.castSucc) - u (0, n.succ.castSucc))) -
        Complex.I * k *
          (halfNodeAvgX u 0 n.succ.castSucc +
            ((h : ℂ) ^ 2 * k ^ 2 / 8) * halfNodeAvgX u 0 n.succ.castSucc +
            (1 / 8 : ℂ) *
              (halfNodeAvgX u 0 n.succ.succ - 2 * halfNodeAvgX u 0 n.succ.castSucc +
                halfNodeAvgX u 0 n.castSucc.castSucc)) :=
  by rfl

@[simp]
theorem sommerfeldRight4Z_extendGridZ {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (n : Fin N) :
    sommerfeldRight4Z h k (extendGridZ u) ((M : ℤ) + 1) ((n.1 : ℤ) + 1) =
      sommerfeldRight4 h k u n := by
  have hm1 : ((M : ℤ) + 1) = (((Fin.last (M + 1)).1 : ℕ) : ℤ) := by simp
  have hm0 : ((M : ℤ) + 1 - 1) = ((((Fin.last M).castSucc).1 : ℕ) : ℤ) := by simp
  have hmH : ((M : ℤ) + 1) = (((Fin.last M).1 : ℕ) : ℤ) + 1 := by simp
  have hnT : ((n.1 : ℤ) + 1 + 1) = ((n.succ.succ.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  have hnB : ((n.1 : ℤ) + 1 - 1) = ((n.castSucc.castSucc.1 : ℕ) : ℤ) := by simp
  have hnC : ((n.1 : ℤ) + 1) = ((n.succ.castSucc.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  rw [sommerfeldRight4Z_def, sommerfeldRight4_def]
  rw [hnT, hnB, hnC]
  rw [hmH, halfNodeAvgXZ_extendGridZ, halfNodeAvgXZ_extendGridZ, halfNodeAvgXZ_extendGridZ]
  have hm1' : (((Fin.last M).1 : ℕ) : ℤ) + 1 = (((Fin.last (M + 1)).1 : ℕ) : ℤ) := by simp
  have hm0' : (((Fin.last M).1 : ℕ) : ℤ) + 1 - 1 = ((((Fin.last M).castSucc).1 : ℕ) : ℤ) := by simp
  rw [hm0', hm1']
  simp only [extendGridZ_coe]

@[simp]
theorem sommerfeldLeft4Z_extendGridZ {M N : ℕ} (h : ℝ) (k : ℂ)
    (u : Fin (M + 2) × Fin (N + 2) → ℂ) (n : Fin N) :
    sommerfeldLeft4Z h k (extendGridZ u) 1 ((n.1 : ℤ) + 1) = sommerfeldLeft4 h k u n := by
  have hnT : ((n.1 : ℤ) + 1 + 1) = ((n.succ.succ.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  have hnB : ((n.1 : ℤ) + 1 - 1) = ((n.castSucc.castSucc.1 : ℕ) : ℤ) := by simp
  have hnC : ((n.1 : ℤ) + 1) = ((n.succ.castSucc.1 : ℕ) : ℤ) := by simp [Fin.val_succ]
  rw [sommerfeldLeft4Z_def, sommerfeldLeft4_def, hnT, hnB, hnC]
  have h1 : (1 : ℤ) = (((0 : Fin (M + 1)).1 : ℕ) : ℤ) + 1 := by simp
  have havgT : halfNodeAvgXZ (extendGridZ u) 1 ((n.succ.succ.1 : ℕ) : ℤ) =
      halfNodeAvgX u 0 n.succ.succ := by
    rw [h1]; exact halfNodeAvgXZ_extendGridZ u 0 n.succ.succ
  have havgC : halfNodeAvgXZ (extendGridZ u) 1 ((n.succ.castSucc.1 : ℕ) : ℤ) =
      halfNodeAvgX u 0 n.succ.castSucc := by
    rw [h1]; exact halfNodeAvgXZ_extendGridZ u 0 n.succ.castSucc
  have havgB : halfNodeAvgXZ (extendGridZ u) 1 ((n.castSucc.castSucc.1 : ℕ) : ℤ) =
      halfNodeAvgX u 0 n.castSucc.castSucc := by
    rw [h1]; exact halfNodeAvgXZ_extendGridZ u 0 n.castSucc.castSucc
  rw [havgT, havgC, havgB]
  have hm1 : (1 : ℤ) = (((Fin.succ (0 : Fin (M + 1))).1 : ℕ) : ℤ) := by simp
  have hm0 : (1 : ℤ) - 1 = (((0 : Fin (M + 2)).1 : ℕ) : ℤ) := by simp
  rw [hm0, hm1]
  simp only [extendGridZ_coe]

end Papers.arxiv_2103_12172
