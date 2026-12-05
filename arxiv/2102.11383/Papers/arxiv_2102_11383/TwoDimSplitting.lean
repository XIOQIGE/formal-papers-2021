module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Hong, Jing-Mei Qiu, "A Generalized
   Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems", arXiv:2102.11383,
   https://arxiv.org/abs/2102.11383, DOI: https://doi.org/10.1016/j.jcp.2022.111160. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11383.SchemeAndConservation
public import Papers.arxiv_2102_11383.AnalyticalBenchmarks

/-!
# Two-Dimensional $Q^k$ Strang-Split GEL RK DG Method and Mass Conservation

Two-dimensional rectangular mesh partitions, tensor-product $Q^k$ modal polynomial spaces,
exact $(k + 1)$-point and $(k + 1)^2$-point Gauss–Legendre modal-to-nodal and nodal-to-modal
bijections, dimensional Strang splitting
$\mathcal{S}_{\Delta t} = \mathcal{S}_x(\Delta t / 2) \circ \mathcal{S}_y(\Delta t) \circ
\mathcal{S}_x(\Delta t / 2)$ for two-dimensional conservative transport
$u_t + (a(x, y, t) u)_x + (b(x, y, t) u)_y = 0$, global periodic mass conservation, and a
concrete $Q^1$ swirling deformation flow witness from `arXiv:2102.11383v1` (*A Generalized
Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems*, Xue Hong and
Jing-Mei Qiu) in Lean with standard Lean axioms.

## Main declarations

* **2D rectangular partitions & $Q^k$ modal space**: `MeshPartition2D`, `MeshPartition2D.cellArea`,
  `MeshPartition2D.cellRect`, `MeshPartition2D.sum_cellArea`, `MeshPartition2D.uniform`,
  `qKCellEval`, `qKCellEval_eq_nested_modalEval`, `integral_qKCellEval`, `totalMass2D`,
  `totalMass2D_eq_sum`.
* **1D Gauss–Legendre quadrature & modal–nodal bijection**: `cellGaussNode`, `cellGaussWeight`,
  `strictMono_cellGaussNode`, `injective_cellGaussNode`, `cellGaussNode_mem_Ioo`,
  `cellGaussWeight_pos`, `sum_cellGaussWeight_poly_eq_integral`,
  `sum_cellGaussWeight_modalEval_eq_integral`, `sum_cellGaussWeight_modalEval_mul_eq_integral`,
  `modalToGaussNodal1D`, `gaussNodalToModal1D`, `gaussNodalToModal1D_modalToGaussNodal1D`,
  `modalToGaussNodal1D_gaussNodalToModal1D`, `cellWidth_mul_gaussNodalToModal1D_zero`.
* **2D tensor-product Gauss–Legendre bijection**: `cellGaussNodeX`, `cellGaussWeightX`,
  `cellGaussNodeY`, `cellGaussWeightY`, `qKModalToNodal`, `qKNodalToModal`,
  `qKNodalToModal_qKModalToNodal`, `qKModalToNodal_qKNodalToModal`, `nodalMass2D`,
  `nodalMass2D_qKModalToNodal`, `totalMass2D_qKNodalToModal`.
* **2D Strang splitting GEL RK DG & periodic mass conservation**: `strangXSweep2D`,
  `strangYSweep2D`, `strangSplit2DGELDGStep`, `nodalMass2D_strangXSweep2D`,
  `nodalMass2D_strangYSweep2D`, `strangSplit2DGELDGStep_mass_conservation`,
  `strangSplit2DGELDGStep_mass_conservation_sspRK3`.
* **Swirling deformation flow periodic witness**: `swirlingVelX_periodic_x`,
  `swirlingVelY_periodic_y`, `witnessSwirlingMesh2D`, `witnessSwirlingDynMeshX1`,
  `witnessSwirlingDynMeshY`, `witnessSwirlingDynMeshX2`,
  `strangSplit2DGELDGStep_swirling_q1_witness`.

## Source correspondence

* `algorithm_Q1.tex` (`arXiv:2102.11383v1`), Section 2.3
  (`lines 740–864`, `\label{eqn: 2d linear equation}`, `\label{splittingk3}`,
  `\label{eqn: split the 2d linear equation 1}`, `\label{eqn: split the 2d linear equation 2}`):
  `MeshPartition2D`, `qKCellEval`, `integral_qKCellEval`, `totalMass2D`, `cellGaussNode`,
  `cellGaussWeight`, `modalToGaussNodal1D`, `gaussNodalToModal1D`, `qKModalToNodal`,
  `qKNodalToModal`, `strangXSweep2D`, `strangYSweep2D`, `strangSplit2DGELDGStep`,
  `strangSplit2DGELDGStep_mass_conservation`.
* `numerical_1.tex` (`arXiv:2102.11383v1`), Example 5.3
  (`lines 728–745`, `\label{swirling deformation}`): `swirlingVelX_periodic_x`,
  `swirlingVelY_periodic_y`, `strangSplit2DGELDGStep_swirling_q1_witness`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Polynomial

namespace Papers.arxiv_2102_11383

/-! ### 1. Two-dimensional rectangular partition and $Q^k$ tensor-product DG space -/

/-- Rectangular partition of $\Omega = [x_a, x_b] \times [y_a, y_b]$ into $N_x \times N_y$ cells
$A_{ij} = I_i^x \times I_j^y$. -/
@[ext]
structure MeshPartition2D (Nx Ny : ℕ) where
  /-- One-dimensional partition in the horizontal `x`-direction. -/
  meshX : MeshPartition1D Nx
  /-- One-dimensional partition in the vertical `y`-direction. -/
  meshY : MeshPartition1D Ny

namespace MeshPartition2D

section Basic

variable {Nx Ny : ℕ} (M : MeshPartition2D Nx Ny)

/-- Left `x`-boundary $x_{i-1/2}$ of cell $A_{ij}$. -/
def cellLeftX (i : Fin Nx) : ℝ := M.meshX.cellLeft i
theorem cellLeftX_def (i : Fin Nx) : M.cellLeftX i = M.meshX.cellLeft i := rfl

/-- Right `x`-boundary $x_{i+1/2}$ of cell $A_{ij}$. -/
def cellRightX (i : Fin Nx) : ℝ := M.meshX.cellRight i
theorem cellRightX_def (i : Fin Nx) : M.cellRightX i = M.meshX.cellRight i := rfl

/-- Horizontal width $\Delta x_i = x_{i+1/2} - x_{i-1/2}$ of cell $A_{ij}$. -/
def cellWidthX (i : Fin Nx) : ℝ := M.meshX.cellWidth i
theorem cellWidthX_def (i : Fin Nx) : M.cellWidthX i = M.meshX.cellWidth i := rfl
theorem cellWidthX_eq (i : Fin Nx) : M.cellWidthX i = M.cellRightX i - M.cellLeftX i := rfl

/-- Bottom `y`-boundary $y_{j-1/2}$ of cell $A_{ij}$. -/
def cellLeftY (j : Fin Ny) : ℝ := M.meshY.cellLeft j
theorem cellLeftY_def (j : Fin Ny) : M.cellLeftY j = M.meshY.cellLeft j := rfl

/-- Top `y`-boundary $y_{j+1/2}$ of cell $A_{ij}$. -/
def cellRightY (j : Fin Ny) : ℝ := M.meshY.cellRight j
theorem cellRightY_def (j : Fin Ny) : M.cellRightY j = M.meshY.cellRight j := rfl

/-- Vertical height $\Delta y_j = y_{j+1/2} - y_{j-1/2}$ of cell $A_{ij}$. -/
def cellWidthY (j : Fin Ny) : ℝ := M.meshY.cellWidth j
theorem cellWidthY_def (j : Fin Ny) : M.cellWidthY j = M.meshY.cellWidth j := rfl
theorem cellWidthY_eq (j : Fin Ny) : M.cellWidthY j = M.cellRightY j - M.cellLeftY j := rfl

/-- Area $|A_{ij}| = \Delta x_i\,\Delta y_j$ of rectangular cell $A_{ij}$. -/
def cellArea (i : Fin Nx) (j : Fin Ny) : ℝ := M.cellWidthX i * M.cellWidthY j
theorem cellArea_def (i : Fin Nx) (j : Fin Ny) :
    M.cellArea i j = M.cellWidthX i * M.cellWidthY j := rfl

/-- Strict ordering $x_{i-1/2} < x_{i+1/2}$ on every column $i$. -/
theorem cellLeftX_lt_cellRightX (i : Fin Nx) : M.cellLeftX i < M.cellRightX i :=
  M.meshX.cellLeft_lt_cellRight i

/-- Strict ordering $y_{j-1/2} < y_{j+1/2}$ on every row $j$. -/
theorem cellLeftY_lt_cellRightY (j : Fin Ny) : M.cellLeftY j < M.cellRightY j :=
  M.meshY.cellLeft_lt_cellRight j

/-- Every cell has strictly positive horizontal width $\Delta x_i > 0$. -/
theorem cellWidthX_pos (i : Fin Nx) : 0 < M.cellWidthX i := M.meshX.cellWidth_pos i

/-- Every cell has strictly positive vertical height $\Delta y_j > 0$. -/
theorem cellWidthY_pos (j : Fin Ny) : 0 < M.cellWidthY j := M.meshY.cellWidth_pos j

/-- Every rectangular cell $A_{ij}$ has strictly positive area $\Delta x_i\,\Delta y_j > 0$. -/
theorem cellArea_pos (i : Fin Nx) (j : Fin Ny) : 0 < M.cellArea i j :=
  mul_pos (M.cellWidthX_pos i) (M.cellWidthY_pos j)

/-- Closed rectangle $A_{ij} = [x_{i-1/2}, x_{i+1/2}] \times [y_{j-1/2}, y_{j+1/2}]$. -/
def cellRect (i : Fin Nx) (j : Fin Ny) : Set (ℝ × ℝ) :=
  M.meshX.cellInterval i ×ˢ M.meshY.cellInterval j
theorem cellRect_def (i : Fin Nx) (j : Fin Ny) :
    M.cellRect i j = M.meshX.cellInterval i ×ˢ M.meshY.cellInterval j := rfl

@[simp, grind =] theorem mem_cellRect_iff {i : Fin Nx} {j : Fin Ny} {z : ℝ × ℝ} :
    z ∈ M.cellRect i j ↔
      (M.cellLeftX i ≤ z.1 ∧ z.1 ≤ M.cellRightX i) ∧
        (M.cellLeftY j ≤ z.2 ∧ z.2 ≤ M.cellRightY j) := Iff.rfl

/-- The rectangular cell areas sum to the total domain area $(x_b - x_a)(y_b - y_a)$. -/
theorem sum_cellArea :
    (∑ i : Fin Nx, ∑ j : Fin Ny, M.cellArea i j) =
      M.meshX.domainLength * M.meshY.domainLength := by
  simp only [cellArea_def, cellWidthX_def, cellWidthY_def, ← Finset.mul_sum,
    MeshPartition1D.sum_cellWidth, ← Finset.sum_mul]

end Basic

/-- Uniform 2D rectangular mesh partitioning $[x_a, x_b] \times [y_a, y_b]$ into $N_x \times N_y$
congruent cells. -/
noncomputable def uniform (xa xb ya yb : ℝ) (Nx Ny : ℕ) (hx : xa < xb) (hy : ya < yb)
    (hNx : 0 < Nx) (hNy : 0 < Ny) : MeshPartition2D Nx Ny where
  meshX := MeshPartition1D.uniform xa xb Nx hx hNx
  meshY := MeshPartition1D.uniform ya yb Ny hy hNy

@[simp, grind =] theorem uniform_meshX (xa xb ya yb : ℝ) (Nx Ny : ℕ) (hx : xa < xb) (hy : ya < yb)
    (hNx : 0 < Nx) (hNy : 0 < Ny) :
    (uniform xa xb ya yb Nx Ny hx hy hNx hNy).meshX =
      MeshPartition1D.uniform xa xb Nx hx hNx := rfl

@[simp, grind =] theorem uniform_meshY (xa xb ya yb : ℝ) (Nx Ny : ℕ) (hx : xa < xb) (hy : ya < yb)
    (hNx : 0 < Nx) (hNy : 0 < Ny) :
    (uniform xa xb ya yb Nx Ny hx hy hNx hNy).meshY =
      MeshPartition1D.uniform ya yb Ny hy hNy := rfl

end MeshPartition2D

section QKModalSpace

variable {Nx Ny : ℕ}

/-- Pointwise evaluation $u_h|_{A_{ij}}(x, y) = \sum_{p=0}^k \sum_{q=0}^k U_{ij}(p, q)\,
\Psi_{i, p}^x(x)\,\Psi_{j, q}^y(y)$ of a $Q^k$ tensor-product modal expansion on cell $A_{ij}$. -/
noncomputable def qKCellEval (M : MeshPartition2D Nx Ny) (i : Fin Nx) (j : Fin Ny) {k : ℕ}
    (Uij : Fin (k + 1) → Fin (k + 1) → ℝ) (x y : ℝ) : ℝ :=
  ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
    Uij p q * (cellLegendrePoly (M.cellLeftX i) (M.cellRightX i) p.val).eval x *
      (cellLegendrePoly (M.cellLeftY j) (M.cellRightY j) q.val).eval y

theorem qKCellEval_def (M : MeshPartition2D Nx Ny) (i : Fin Nx) (j : Fin Ny) {k : ℕ}
    (Uij : Fin (k + 1) → Fin (k + 1) → ℝ) (x y : ℝ) :
    qKCellEval M i j Uij x y = ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
      Uij p q * (cellLegendrePoly (M.cellLeftX i) (M.cellRightX i) p.val).eval x *
        (cellLegendrePoly (M.cellLeftY j) (M.cellRightY j) q.val).eval y := rfl

@[simp, grind =] theorem qKCellEval_zero (M : MeshPartition2D Nx Ny) (i : Fin Nx) (j : Fin Ny)
    (k : ℕ) (x y : ℝ) :
    qKCellEval M i j (0 : Fin (k + 1) → Fin (k + 1) → ℝ) x y = 0 := by
  simp [qKCellEval_def]

/-- Factorization of `qKCellEval` as nested 1D `modalEval` expansions in `y` and `x`. -/
theorem qKCellEval_eq_nested_modalEval (M : MeshPartition2D Nx Ny) (i : Fin Nx) (j : Fin Ny)
    {k : ℕ} (Uij : Fin (k + 1) → Fin (k + 1) → ℝ) (x y : ℝ) :
    qKCellEval M i j Uij x y =
      modalEval (M.cellLeftY j) (M.cellRightY j)
        (fun q ↦ modalEval (M.cellLeftX i) (M.cellRightX i) (fun p ↦ Uij p q) x) y := by
  rw [qKCellEval_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp only
  rw [modalEval_def, Finset.sum_mul]

/-- Exact 2D cell integral formula: integrating $u_h|_{A_{ij}}(x, y)$ over $A_{ij}$ recovers
$\Delta x_i\,\Delta y_j\,U_{ij}(0, 0)$. -/
theorem integral_qKCellEval (M : MeshPartition2D Nx Ny) (i : Fin Nx) (j : Fin Ny) {k : ℕ}
    (Uij : Fin (k + 1) → Fin (k + 1) → ℝ) :
    (∫ x in M.cellLeftX i..M.cellRightX i,
      ∫ y in M.cellLeftY j..M.cellRightY j, qKCellEval M i j Uij x y) =
      M.cellArea i j * Uij 0 0 := by
  have hy : ∀ x : ℝ, (∫ y in M.cellLeftY j..M.cellRightY j, qKCellEval M i j Uij x y) =
      M.cellWidthY j * modalEval (M.cellLeftX i) (M.cellRightX i) (fun p ↦ Uij p 0) x := fun x ↦ by
    simp_rw [qKCellEval_eq_nested_modalEval]
    rw [integral_modalEval (M.cellLeftY_lt_cellRightY j) _, ← M.cellWidthY_eq]
  simp_rw [hy]
  rw [intervalIntegral.integral_const_mul, integral_modalEval (M.cellLeftX_lt_cellRightX i) _,
    ← M.cellWidthX_eq, M.cellArea_def]
  ring

/-- Total 2D mass $\sum_{i, j} \int_{x_{i-1/2}}^{x_{i+1/2}} \int_{y_{j-1/2}}^{y_{j+1/2}}
u_h|_{A_{ij}}(x, y)\,\mathrm{d}y\,\mathrm{d}x$ of a broken $Q^k$ modal state `U`. -/
noncomputable def totalMass2D (M : MeshPartition2D Nx Ny) {k : ℕ}
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) : ℝ :=
  ∑ i : Fin Nx, ∑ j : Fin Ny,
    ∫ x in M.cellLeftX i..M.cellRightX i,
      ∫ y in M.cellLeftY j..M.cellRightY j, qKCellEval M i j (U i j) x y

theorem totalMass2D_def (M : MeshPartition2D Nx Ny) {k : ℕ}
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    totalMass2D M U = ∑ i : Fin Nx, ∑ j : Fin Ny,
      ∫ x in M.cellLeftX i..M.cellRightX i,
        ∫ y in M.cellLeftY j..M.cellRightY j, qKCellEval M i j (U i j) x y := rfl

/-- Closed-form modal expression $\sum_{i, j} \Delta x_i\,\Delta y_j\,U_{ij}(0, 0)$ for
`totalMass2D`. -/
theorem totalMass2D_eq_sum (M : MeshPartition2D Nx Ny) {k : ℕ}
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    totalMass2D M U = ∑ i : Fin Nx, ∑ j : Fin Ny, M.cellArea i j * U i j 0 0 := by
  simp_rw [totalMass2D_def, integral_qKCellEval]

end QKModalSpace

/-! ### 2. One-dimensional Gauss–Legendre quadrature and modal–nodal bijection -/

section GaussQuadrature1D

/-- Mapped $(k + 1)$-point Gauss–Legendre node $x_p = a + (b - a)\,\xi_p$ on $[a, b]$. -/
noncomputable def cellGaussNode (a b : ℝ) (k : ℕ) (p : Fin (k + 1)) : ℝ :=
  a + (b - a) * Quadrature.gaussLegendreUnitNodes k p

theorem cellGaussNode_def (a b : ℝ) (k : ℕ) (p : Fin (k + 1)) :
    cellGaussNode a b k p = a + (b - a) * Quadrature.gaussLegendreUnitNodes k p := rfl

/-- Mapped $(k + 1)$-point Gauss–Legendre quadrature weight $w_p = (b - a)\,\omega_p$ on $[a, b]$.
-/
noncomputable def cellGaussWeight (a b : ℝ) (k : ℕ) (p : Fin (k + 1)) : ℝ :=
  (b - a) * (Quadrature.gaussLegendreUnitRule k).weights p

theorem cellGaussWeight_def (a b : ℝ) (k : ℕ) (p : Fin (k + 1)) :
    cellGaussWeight a b k p = (b - a) * (Quadrature.gaussLegendreUnitRule k).weights p := rfl

/-- When $a < b$, the mapped Gauss–Legendre nodes `cellGaussNode a b k` are strictly increasing. -/
theorem strictMono_cellGaussNode {a b : ℝ} (hab : a < b) (k : ℕ) :
    StrictMono (cellGaussNode a b k) := by
  intro p₁ p₂ hp
  simp only [cellGaussNode_def]
  have hmul := mul_lt_mul_of_pos_left
    (Quadrature.strictMono_gaussLegendreUnitNodes k hp) (sub_pos.mpr hab)
  linarith

/-- When $a < b$, the mapped Gauss–Legendre nodes `cellGaussNode a b k` are pairwise distinct. -/
theorem injective_cellGaussNode {a b : ℝ} (hab : a < b) (k : ℕ) :
    Function.Injective (cellGaussNode a b k) :=
  (strictMono_cellGaussNode hab k).injective

/-- When $a < b$, every mapped Gauss–Legendre node lies in the open interval $(a, b)$. -/
theorem cellGaussNode_mem_Ioo {a b : ℝ} (hab : a < b) (k : ℕ) (p : Fin (k + 1)) :
    cellGaussNode a b k p ∈ Ioo a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨h0, h1⟩ := Quadrature.gaussLegendreUnitNodes_mem_Ioo k p
  rw [cellGaussNode_def, mem_Ioo]
  exact ⟨by nlinarith, by nlinarith⟩

/-- When $a < b$, every mapped Gauss–Legendre node lies in the closed interval $[a, b]$. -/
theorem cellGaussNode_mem_Icc {a b : ℝ} (hab : a < b) (k : ℕ) (p : Fin (k + 1)) :
    cellGaussNode a b k p ∈ Icc a b :=
  Ioo_subset_Icc_self (cellGaussNode_mem_Ioo hab k p)

/-- When $a < b$, every mapped Gauss–Legendre weight is strictly positive. -/
theorem cellGaussWeight_pos {a b : ℝ} (hab : a < b) (k : ℕ) (p : Fin (k + 1)) :
    0 < cellGaussWeight a b k p :=
  mul_pos (sub_pos.mpr hab) (Quadrature.isPositive_gaussLegendreUnitRule k p)

/-- The mapped Gauss–Legendre weights on $[a, b]$ sum to $b - a$. -/
@[simp, grind =] theorem sum_cellGaussWeight (a b : ℝ) (k : ℕ) :
    (∑ p : Fin (k + 1), cellGaussWeight a b k p) = b - a := by
  simp only [cellGaussWeight_def, ← Finset.mul_sum,
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule k).sum_weights, mul_one]

/-- **Exact Gauss–Legendre polynomial quadrature on $[a, b]$**: the $(k + 1)$-point rule
integrates every polynomial `P : ℝ[X]` of degree at most $2k + 1$ exactly on $[a, b]$. -/
theorem sum_cellGaussWeight_poly_eq_integral (a b : ℝ) (k : ℕ) {P : ℝ[X]}
    (hP : P.natDegree ≤ 2 * k + 1) :
    (∑ p : Fin (k + 1), cellGaussWeight a b k p * P.eval (cellGaussNode a b k p)) =
      ∫ x in a..b, P.eval x := by
  have hquad := (Quadrature.isExactOfDegree_gaussLegendreUnitRule k).evalInterval_poly
    a (b - a) hP
  rw [Quadrature.UnitRule.evalInterval_apply] at hquad
  simpa only [cellGaussWeight_def, cellGaussNode_def, Quadrature.gaussLegendreUnitRule_nodes,
    smul_eq_mul, add_sub_cancel, ← mul_assoc, Finset.mul_sum] using hquad

/-- Exact Gauss–Legendre quadrature for any degree-`k` modal polynomial `modalEval a b U`. -/
theorem sum_cellGaussWeight_modalEval_eq_integral (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) :
    (∑ p : Fin (k + 1), cellGaussWeight a b k p * modalEval a b U (cellGaussNode a b k p)) =
      ∫ x in a..b, modalEval a b U x := by
  have hdeg : (modalPoly a b U).natDegree ≤ 2 * k + 1 :=
    (natDegree_modalPoly_le a b U).trans (by omega)
  simpa only [eval_modalPoly] using sum_cellGaussWeight_poly_eq_integral a b k hdeg

/-- Exact Gauss–Legendre quadrature for the inner product of `modalEval a b U` against the
`m`-th Legendre basis polynomial `cellLegendrePoly a b m.val`. -/
theorem sum_cellGaussWeight_modalEval_mul_eq_integral (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ)
    (m : Fin (k + 1)) :
    (∑ p : Fin (k + 1),
      cellGaussWeight a b k p * modalEval a b U (cellGaussNode a b k p) *
        (cellLegendrePoly a b m.val).eval (cellGaussNode a b k p)) =
      ∫ x in a..b, modalEval a b U x * (cellLegendrePoly a b m.val).eval x := by
  let P : ℝ[X] := modalPoly a b U * cellLegendrePoly a b m.val
  have hdeg : P.natDegree ≤ 2 * k + 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := natDegree_modalPoly_le a b U
    have h2 := (natDegree_cellLegendrePoly_le a b m.val).trans (Nat.le_of_lt_succ m.isLt)
    omega
  have hquad := sum_cellGaussWeight_poly_eq_integral a b k hdeg
  simpa only [P, Polynomial.eval_mul, eval_modalPoly, mul_assoc] using hquad

/-- Forward 1D modal-to-nodal transform evaluating a $P^k$ modal expansion at the $(k + 1)$
Gauss–Legendre nodes on $[a, b]$. -/
noncomputable def modalToGaussNodal1D (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) :
    Fin (k + 1) → ℝ :=
  fun p ↦ modalEval a b U (cellGaussNode a b k p)

theorem modalToGaussNodal1D_def (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ) :
    modalToGaussNodal1D a b U = fun p ↦ modalEval a b U (cellGaussNode a b k p) := rfl

@[simp, grind =] theorem modalToGaussNodal1D_apply (a b : ℝ) {k : ℕ} (U : Fin (k + 1) → ℝ)
    (p : Fin (k + 1)) :
    modalToGaussNodal1D a b U p = modalEval a b U (cellGaussNode a b k p) := rfl

/-- Inverse 1D nodal-to-modal transform recovering $P^k$ modal coefficients on $[a, b]$ from
values at the $(k + 1)$ Gauss–Legendre nodes via discrete Gauss–Legendre $L^2$ projection. -/
noncomputable def gaussNodalToModal1D (a b : ℝ) {k : ℕ} (V : Fin (k + 1) → ℝ) :
    Fin (k + 1) → ℝ :=
  fun m ↦ (b - a)⁻¹ * ∑ p : Fin (k + 1),
    cellGaussWeight a b k p * V p * (cellLegendrePoly a b m.val).eval (cellGaussNode a b k p)

theorem gaussNodalToModal1D_def (a b : ℝ) {k : ℕ} (V : Fin (k + 1) → ℝ) :
    gaussNodalToModal1D a b V = fun m ↦ (b - a)⁻¹ * ∑ p : Fin (k + 1),
      cellGaussWeight a b k p * V p * (cellLegendrePoly a b m.val).eval (cellGaussNode a b k p) :=
  rfl

@[simp, grind =] theorem gaussNodalToModal1D_apply (a b : ℝ) {k : ℕ} (V : Fin (k + 1) → ℝ)
    (m : Fin (k + 1)) :
    gaussNodalToModal1D a b V m = (b - a)⁻¹ * ∑ p : Fin (k + 1),
      cellGaussWeight a b k p * V p * (cellLegendrePoly a b m.val).eval (cellGaussNode a b k p) :=
  rfl

/-- Left-inverse property on $[a, b]$ ($a < b$): converting modal coefficients to Gauss nodal
values and back recovers the exact modal vector. -/
@[simp, grind =] theorem gaussNodalToModal1D_modalToGaussNodal1D {a b : ℝ} (hab : a < b) {k : ℕ}
    (U : Fin (k + 1) → ℝ) :
    gaussNodalToModal1D a b (modalToGaussNodal1D a b U) = U := by
  ext m
  rw [gaussNodalToModal1D_apply]
  simp_rw [modalToGaussNodal1D_apply]
  rw [sum_cellGaussWeight_modalEval_mul_eq_integral a b U m, ← modalProject_apply,
    modalProject_modalEval hab U]

/-- Right-inverse property on $[a, b]$ ($a < b$): reconstructing a $P^k$ polynomial from Gauss
nodal values and re-evaluating at the Gauss nodes recovers the exact nodal vector. -/
@[simp, grind =] theorem modalToGaussNodal1D_gaussNodalToModal1D {a b : ℝ} (hab : a < b) {k : ℕ}
    (V : Fin (k + 1) → ℝ) :
    modalToGaussNodal1D a b (gaussNodalToModal1D a b V) = V := by
  let ξ : Fin (k + 1) → ℝ := cellGaussNode a b k
  have hξ : Function.Injective ξ := injective_cellGaussNode hab k
  let p : ℝ[X] := Lagrange.interpolate Finset.univ ξ V
  have hp_deg : p.natDegree ≤ k := by
    have hlt : p.degree < (Finset.univ : Finset (Fin (k + 1))).card :=
      Lagrange.degree_interpolate_lt V hξ.injOn
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    rcases eq_or_ne p 0 with hp0 | hp0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hp_node : ∀ q : Fin (k + 1), p.eval (ξ q) = V q := fun q ↦
    Lagrange.eval_interpolate_at_node V hξ.injOn (Finset.mem_univ q)
  let U : Fin (k + 1) → ℝ := modalProject a b k (fun x ↦ p.eval x)
  have hUV : modalToGaussNodal1D a b U = V := by
    ext q
    rw [modalToGaussNodal1D_apply]
    exact (modalEval_modalProject_of_natDegree_le hab hp_deg (ξ q)).trans (hp_node q)
  rw [← hUV, gaussNodalToModal1D_modalToGaussNodal1D hab U]

/-- Mode `0` of `gaussNodalToModal1D` recovers the Gauss-weighted nodal sum divided by `b - a`. -/
theorem cellWidth_mul_gaussNodalToModal1D_zero {a b : ℝ} (hab : a < b) {k : ℕ}
    (V : Fin (k + 1) → ℝ) :
    (b - a) * gaussNodalToModal1D a b V 0 =
      ∑ p : Fin (k + 1), cellGaussWeight a b k p * V p := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [gaussNodalToModal1D_apply, mul_inv_cancel_left₀ hba]
  simp

end GaussQuadrature1D

/-! ### 3. Two-dimensional $(k + 1)^2$ tensor-product Gauss–Legendre bijection -/

section GaussQuadrature2D

variable {Nx Ny : ℕ}

/-- Horizontal Gauss–Legendre node $x_{i, p}$ in cell $A_{ij}$. -/
noncomputable def cellGaussNodeX (M : MeshPartition2D Nx Ny) (i : Fin Nx) (k : ℕ)
    (p : Fin (k + 1)) : ℝ :=
  cellGaussNode (M.cellLeftX i) (M.cellRightX i) k p

theorem cellGaussNodeX_def (M : MeshPartition2D Nx Ny) (i : Fin Nx) (k : ℕ)
    (p : Fin (k + 1)) :
    cellGaussNodeX M i k p = cellGaussNode (M.cellLeftX i) (M.cellRightX i) k p := rfl

/-- Horizontal Gauss–Legendre quadrature weight $w_{i, p}^x$ in cell $A_{ij}$. -/
noncomputable def cellGaussWeightX (M : MeshPartition2D Nx Ny) (i : Fin Nx) (k : ℕ)
    (p : Fin (k + 1)) : ℝ :=
  cellGaussWeight (M.cellLeftX i) (M.cellRightX i) k p

theorem cellGaussWeightX_def (M : MeshPartition2D Nx Ny) (i : Fin Nx) (k : ℕ)
    (p : Fin (k + 1)) :
    cellGaussWeightX M i k p = cellGaussWeight (M.cellLeftX i) (M.cellRightX i) k p := rfl

/-- Vertical Gauss–Legendre node $y_{j, q}$ in cell $A_{ij}$. -/
noncomputable def cellGaussNodeY (M : MeshPartition2D Nx Ny) (j : Fin Ny) (k : ℕ)
    (q : Fin (k + 1)) : ℝ :=
  cellGaussNode (M.cellLeftY j) (M.cellRightY j) k q

theorem cellGaussNodeY_def (M : MeshPartition2D Nx Ny) (j : Fin Ny) (k : ℕ)
    (q : Fin (k + 1)) :
    cellGaussNodeY M j k q = cellGaussNode (M.cellLeftY j) (M.cellRightY j) k q := rfl

/-- Vertical Gauss–Legendre quadrature weight $w_{j, q}^y$ in cell $A_{ij}$. -/
noncomputable def cellGaussWeightY (M : MeshPartition2D Nx Ny) (j : Fin Ny) (k : ℕ)
    (q : Fin (k + 1)) : ℝ :=
  cellGaussWeight (M.cellLeftY j) (M.cellRightY j) k q

theorem cellGaussWeightY_def (M : MeshPartition2D Nx Ny) (j : Fin Ny) (k : ℕ)
    (q : Fin (k + 1)) :
    cellGaussWeightY M j k q = cellGaussWeight (M.cellLeftY j) (M.cellRightY j) k q := rfl

/-- Forward 2D tensor-product modal-to-nodal transform evaluating $u_h|_{A_{ij}}$ at the
$(k + 1)^2$ Gauss–Legendre nodes $(x_{i, p}, y_{j, q})$ of cell $A_{ij}$. -/
noncomputable def qKModalToNodal (M : MeshPartition2D Nx Ny) (i : Fin Nx) (j : Fin Ny) {k : ℕ}
    (Uij : Fin (k + 1) → Fin (k + 1) → ℝ) : Fin (k + 1) → Fin (k + 1) → ℝ :=
  fun p q ↦ qKCellEval M i j Uij (cellGaussNodeX M i k p) (cellGaussNodeY M j k q)

theorem qKModalToNodal_def (M : MeshPartition2D Nx Ny) (i : Fin Nx) (j : Fin Ny) {k : ℕ}
    (Uij : Fin (k + 1) → Fin (k + 1) → ℝ) :
    qKModalToNodal M i j Uij = fun p q ↦
      qKCellEval M i j Uij (cellGaussNodeX M i k p) (cellGaussNodeY M j k q) := rfl

@[simp, grind =] theorem qKModalToNodal_apply (M : MeshPartition2D Nx Ny) (i : Fin Nx)
    (j : Fin Ny) {k : ℕ} (Uij : Fin (k + 1) → Fin (k + 1) → ℝ) (p q : Fin (k + 1)) :
    qKModalToNodal M i j Uij p q =
      qKCellEval M i j Uij (cellGaussNodeX M i k p) (cellGaussNodeY M j k q) := rfl

/-- Tensor-product decomposition of `qKModalToNodal` into 1D `modalToGaussNodal1D` maps along `y`
and `x`. -/
theorem qKModalToNodal_eq_nested_1d (M : MeshPartition2D Nx Ny) (i : Fin Nx) (j : Fin Ny) {k : ℕ}
    (Uij : Fin (k + 1) → Fin (k + 1) → ℝ) :
    qKModalToNodal M i j Uij = fun p q ↦
      modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i)
        (fun m ↦ modalToGaussNodal1D (M.cellLeftY j) (M.cellRightY j) (Uij m) q) p := by
  ext p q
  rw [qKModalToNodal_apply, qKCellEval_def, modalToGaussNodal1D_apply, modalEval_def,
    cellGaussNodeX_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [modalToGaussNodal1D_apply, modalEval_def, cellGaussNodeY_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Inverse 2D tensor-product nodal-to-modal transform mapping $(k + 1)^2$ Gauss–Legendre nodal
values on cell $A_{ij}$ to $Q^k$ modal coefficients. -/
noncomputable def qKNodalToModal (M : MeshPartition2D Nx Ny) (i : Fin Nx) (j : Fin Ny) {k : ℕ}
    (Vij : Fin (k + 1) → Fin (k + 1) → ℝ) : Fin (k + 1) → Fin (k + 1) → ℝ :=
  fun m n ↦ gaussNodalToModal1D (M.cellLeftX i) (M.cellRightX i)
    (fun p ↦ gaussNodalToModal1D (M.cellLeftY j) (M.cellRightY j) (Vij p) n) m

theorem qKNodalToModal_def (M : MeshPartition2D Nx Ny) (i : Fin Nx) (j : Fin Ny) {k : ℕ}
    (Vij : Fin (k + 1) → Fin (k + 1) → ℝ) :
    qKNodalToModal M i j Vij = fun m n ↦ gaussNodalToModal1D (M.cellLeftX i) (M.cellRightX i)
      (fun p ↦ gaussNodalToModal1D (M.cellLeftY j) (M.cellRightY j) (Vij p) n) m := rfl

@[simp, grind =] theorem qKNodalToModal_apply (M : MeshPartition2D Nx Ny) (i : Fin Nx)
    (j : Fin Ny) {k : ℕ} (Vij : Fin (k + 1) → Fin (k + 1) → ℝ) (m n : Fin (k + 1)) :
    qKNodalToModal M i j Vij m n = gaussNodalToModal1D (M.cellLeftX i) (M.cellRightX i)
      (fun p ↦ gaussNodalToModal1D (M.cellLeftY j) (M.cellRightY j) (Vij p) n) m := rfl

/-- Left-inverse property of the 2D tensor-product Gauss–Legendre transform on cell $A_{ij}$. -/
@[simp, grind =] theorem qKNodalToModal_qKModalToNodal (M : MeshPartition2D Nx Ny) (i : Fin Nx)
    (j : Fin Ny) {k : ℕ} (Uij : Fin (k + 1) → Fin (k + 1) → ℝ) :
    qKNodalToModal M i j (qKModalToNodal M i j Uij) = Uij := by
  ext m n
  rw [qKNodalToModal_apply, qKModalToNodal_eq_nested_1d]
  have hy : ∀ p : Fin (k + 1),
      gaussNodalToModal1D (M.cellLeftY j) (M.cellRightY j)
        (fun q ↦ modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i)
          (fun m' ↦ modalToGaussNodal1D (M.cellLeftY j) (M.cellRightY j) (Uij m') q) p) n =
      modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i) (fun m' ↦ Uij m' n) p := fun p ↦ by
    have hcomm : (fun q ↦ modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i)
        (fun m' ↦ modalToGaussNodal1D (M.cellLeftY j) (M.cellRightY j) (Uij m') q) p) =
        modalToGaussNodal1D (M.cellLeftY j) (M.cellRightY j)
          (fun n' ↦ modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i)
            (fun m' ↦ Uij m' n') p) := by
      ext q
      simp only [modalToGaussNodal1D_apply, modalEval_def, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun m' _ ↦ by ring
    rw [hcomm, gaussNodalToModal1D_modalToGaussNodal1D (M.cellLeftY_lt_cellRightY j)]
  simp_rw [hy]
  exact congrFun (gaussNodalToModal1D_modalToGaussNodal1D (M.cellLeftX_lt_cellRightX i)
    (fun m' ↦ Uij m' n)) m

/-- Right-inverse property of the 2D tensor-product Gauss–Legendre transform on cell $A_{ij}$. -/
@[simp, grind =] theorem qKModalToNodal_qKNodalToModal (M : MeshPartition2D Nx Ny) (i : Fin Nx)
    (j : Fin Ny) {k : ℕ} (Vij : Fin (k + 1) → Fin (k + 1) → ℝ) :
    qKModalToNodal M i j (qKNodalToModal M i j Vij) = Vij := by
  rw [qKModalToNodal_eq_nested_1d]
  ext p q
  have hx : ∀ n : Fin (k + 1),
      modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i)
        (fun m ↦ qKNodalToModal M i j Vij m n) p =
      gaussNodalToModal1D (M.cellLeftY j) (M.cellRightY j) (Vij p) n := fun n ↦
    congrFun (modalToGaussNodal1D_gaussNodalToModal1D (M.cellLeftX_lt_cellRightX i)
      (fun p' ↦ gaussNodalToModal1D (M.cellLeftY j) (M.cellRightY j) (Vij p') n)) p
  have hcomm : (fun n ↦ modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i)
      (fun m ↦ qKNodalToModal M i j Vij m n) p) =
      fun n ↦ gaussNodalToModal1D (M.cellLeftY j) (M.cellRightY j) (Vij p) n := funext hx
  have hswap : modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i)
      (fun m ↦ modalToGaussNodal1D (M.cellLeftY j) (M.cellRightY j)
        (qKNodalToModal M i j Vij m) q) p =
      modalToGaussNodal1D (M.cellLeftY j) (M.cellRightY j)
        (fun n ↦ modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i)
          (fun m ↦ qKNodalToModal M i j Vij m n) p) q := by
    simp only [modalToGaussNodal1D_apply, modalEval_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hswap, hcomm]
  exact congrFun (modalToGaussNodal1D_gaussNodalToModal1D (M.cellLeftY_lt_cellRightY j)
    (Vij p)) q

/-- Total discrete 2D Gauss–Legendre quadrature mass across all $(k + 1)^2$ nodes of all cells
$A_{ij}$. -/
noncomputable def nodalMass2D (M : MeshPartition2D Nx Ny) {k : ℕ}
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) : ℝ :=
  ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
    cellGaussWeightX M i k p * cellGaussWeightY M j k q * V i j p q

theorem nodalMass2D_def (M : MeshPartition2D Nx Ny) {k : ℕ}
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    nodalMass2D M V = ∑ i : Fin Nx, ∑ j : Fin Ny, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
      cellGaussWeightX M i k p * cellGaussWeightY M j k q * V i j p q := rfl

/-- Converting a 2D $Q^k$ modal state to Gauss–Legendre nodal values preserves total 2D mass. -/
theorem nodalMass2D_qKModalToNodal (M : MeshPartition2D Nx Ny) {k : ℕ}
    (U : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    nodalMass2D M (fun i j ↦ qKModalToNodal M i j (U i j)) = totalMass2D M U := by
  rw [nodalMass2D_def, totalMass2D_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ∀ p : Fin (k + 1),
      (∑ q : Fin (k + 1), cellGaussWeightX M i k p * cellGaussWeightY M j k q *
        qKModalToNodal M i j (U i j) p q) =
      cellGaussWeightX M i k p *
        (M.cellWidthY j * modalEval (M.cellLeftX i) (M.cellRightX i) (fun m ↦ U i j m 0)
          (cellGaussNodeX M i k p)) := fun p ↦ by
    have hterm : ∀ q : Fin (k + 1),
        cellGaussWeightX M i k p * cellGaussWeightY M j k q * qKModalToNodal M i j (U i j) p q =
        cellGaussWeightX M i k p * (cellGaussWeight (M.cellLeftY j) (M.cellRightY j) k q *
          modalEval (M.cellLeftY j) (M.cellRightY j)
            (fun n ↦ modalEval (M.cellLeftX i) (M.cellRightX i) (fun m ↦ U i j m n)
              (cellGaussNodeX M i k p))
            (cellGaussNode (M.cellLeftY j) (M.cellRightY j) k q)) := fun q ↦ by
      rw [qKModalToNodal_apply, qKCellEval_eq_nested_modalEval, cellGaussWeightY_def,
        cellGaussNodeY_def]
      ring
    simp_rw [hterm, ← Finset.mul_sum, sum_cellGaussWeight_modalEval_eq_integral,
      integral_modalEval (M.cellLeftY_lt_cellRightY j), ← M.cellWidthY_eq]
  simp_rw [hinner]
  have houter : (∑ p : Fin (k + 1), cellGaussWeightX M i k p *
      (M.cellWidthY j * modalEval (M.cellLeftX i) (M.cellRightX i) (fun m ↦ U i j m 0)
        (cellGaussNodeX M i k p))) =
      M.cellWidthY j * ∑ p : Fin (k + 1),
        cellGaussWeight (M.cellLeftX i) (M.cellRightX i) k p *
          modalEval (M.cellLeftX i) (M.cellRightX i) (fun m ↦ U i j m 0)
            (cellGaussNode (M.cellLeftX i) (M.cellRightX i) k p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [cellGaussWeightX_def, cellGaussNodeX_def]; ring
  rw [houter, sum_cellGaussWeight_modalEval_eq_integral,
    integral_modalEval (M.cellLeftX_lt_cellRightX i), ← M.cellWidthX_eq, M.cellArea_def]
  ring

/-- Converting 2D Gauss–Legendre nodal values back to $Q^k$ modal coefficients preserves total 2D
mass. -/
theorem totalMass2D_qKNodalToModal (M : MeshPartition2D Nx Ny) {k : ℕ}
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    totalMass2D M (fun i j ↦ qKNodalToModal M i j (V i j)) = nodalMass2D M V := by
  have hinv : (fun i j ↦ qKModalToNodal M i j (qKNodalToModal M i j (V i j))) = V := by
    ext i j p q; exact congrFun (congrFun (qKModalToNodal_qKNodalToModal M i j (V i j)) p) q
  rw [← nodalMass2D_qKModalToNodal, hinv]

end GaussQuadrature2D

/-! ### 4. Two-dimensional Strang-split GEL RK DG scheme and periodic mass conservation -/

section StrangSplitting2D

variable {Nx Ny : ℕ}

/-- One-dimensional `x`-direction GEL RK DG sweep $\mathcal{S}_x$: along each horizontal Gauss
line $y = y_{j, q}$, maps the $(k + 1)$ nodal values in each cell $I_i^x$ to $P^k$ modal
coefficients, advances by 1D periodic `geldgPeriodicRKStep` with velocity $a(\cdot, y_{j, q}, t)$,
and maps back to the $(k + 1)$ Gauss nodes. -/
noncomputable def strangXSweep2D (M : MeshPartition2D Nx Ny) (hNx : 0 < Nx)
    (a : ℝ → ℝ → ℝ → ℝ) (numFluxX : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dx : Fin Ny → Fin (k + 1) → DynamicMesh1D Nx)
    (αX : Fin Ny → Fin (k + 1) → Fin Nx → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ :=
  fun i j p q ↦
    let Uin : Fin Nx → Fin (k + 1) → ℝ := fun i' ↦
      gaussNodalToModal1D (M.cellLeftX i') (M.cellRightX i') (fun p' ↦ V i' j p' q)
    let Uout : Fin Nx → Fin (k + 1) → ℝ :=
      geldgPeriodicRKStep (Dx j q) hNx (fun x t ↦ a x (cellGaussNodeY M j k q) t)
        numFluxX (αX j q) rk k Uin
    modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i) (Uout i) p

theorem strangXSweep2D_def (M : MeshPartition2D Nx Ny) (hNx : 0 < Nx)
    (a : ℝ → ℝ → ℝ → ℝ) (numFluxX : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dx : Fin Ny → Fin (k + 1) → DynamicMesh1D Nx)
    (αX : Fin Ny → Fin (k + 1) → Fin Nx → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    strangXSweep2D M hNx a numFluxX Dx αX rk V = fun i j p q ↦
      let Uin : Fin Nx → Fin (k + 1) → ℝ := fun i' ↦
        gaussNodalToModal1D (M.cellLeftX i') (M.cellRightX i') (fun p' ↦ V i' j p' q)
      let Uout : Fin Nx → Fin (k + 1) → ℝ :=
        geldgPeriodicRKStep (Dx j q) hNx (fun x t ↦ a x (cellGaussNodeY M j k q) t)
          numFluxX (αX j q) rk k Uin
      modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i) (Uout i) p := rfl

@[simp, grind =] theorem strangXSweep2D_apply (M : MeshPartition2D Nx Ny) (hNx : 0 < Nx)
    (a : ℝ → ℝ → ℝ → ℝ) (numFluxX : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dx : Fin Ny → Fin (k + 1) → DynamicMesh1D Nx)
    (αX : Fin Ny → Fin (k + 1) → Fin Nx → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) :
    strangXSweep2D M hNx a numFluxX Dx αX rk V i j p q =
      modalToGaussNodal1D (M.cellLeftX i) (M.cellRightX i)
        (geldgPeriodicRKStep (Dx j q) hNx (fun x t ↦ a x (cellGaussNodeY M j k q) t)
          numFluxX (αX j q) rk k
          (fun i' ↦ gaussNodalToModal1D (M.cellLeftX i') (M.cellRightX i')
            (fun p' ↦ V i' j p' q)) i) p := rfl

/-- One-dimensional `y`-direction GEL RK DG sweep $\mathcal{S}_y$: along each vertical Gauss line
$x = x_{i, p}$, maps the $(k + 1)$ nodal values in each cell $I_j^y$ to $P^k$ modal coefficients,
advances by 1D periodic `geldgPeriodicRKStep` with velocity $b(x_{i, p}, \cdot, t)$, and maps
back to the $(k + 1)$ Gauss nodes. -/
noncomputable def strangYSweep2D (M : MeshPartition2D Nx Ny) (hNy : 0 < Ny)
    (b : ℝ → ℝ → ℝ → ℝ) (numFluxY : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dy : Fin Nx → Fin (k + 1) → DynamicMesh1D Ny)
    (αY : Fin Nx → Fin (k + 1) → Fin Ny → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ :=
  fun i j p q ↦
    let Uin : Fin Ny → Fin (k + 1) → ℝ := fun j' ↦
      gaussNodalToModal1D (M.cellLeftY j') (M.cellRightY j') (fun q' ↦ V i j' p q')
    let Uout : Fin Ny → Fin (k + 1) → ℝ :=
      geldgPeriodicRKStep (Dy i p) hNy (fun y t ↦ b (cellGaussNodeX M i k p) y t)
        numFluxY (αY i p) rk k Uin
    modalToGaussNodal1D (M.cellLeftY j) (M.cellRightY j) (Uout j) q

theorem strangYSweep2D_def (M : MeshPartition2D Nx Ny) (hNy : 0 < Ny)
    (b : ℝ → ℝ → ℝ → ℝ) (numFluxY : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dy : Fin Nx → Fin (k + 1) → DynamicMesh1D Ny)
    (αY : Fin Nx → Fin (k + 1) → Fin Ny → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    strangYSweep2D M hNy b numFluxY Dy αY rk V = fun i j p q ↦
      let Uin : Fin Ny → Fin (k + 1) → ℝ := fun j' ↦
        gaussNodalToModal1D (M.cellLeftY j') (M.cellRightY j') (fun q' ↦ V i j' p q')
      let Uout : Fin Ny → Fin (k + 1) → ℝ :=
        geldgPeriodicRKStep (Dy i p) hNy (fun y t ↦ b (cellGaussNodeX M i k p) y t)
          numFluxY (αY i p) rk k Uin
      modalToGaussNodal1D (M.cellLeftY j) (M.cellRightY j) (Uout j) q := rfl

@[simp, grind =] theorem strangYSweep2D_apply (M : MeshPartition2D Nx Ny) (hNy : 0 < Ny)
    (b : ℝ → ℝ → ℝ → ℝ) (numFluxY : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dy : Fin Nx → Fin (k + 1) → DynamicMesh1D Ny)
    (αY : Fin Nx → Fin (k + 1) → Fin Ny → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) (p q : Fin (k + 1)) :
    strangYSweep2D M hNy b numFluxY Dy αY rk V i j p q =
      modalToGaussNodal1D (M.cellLeftY j) (M.cellRightY j)
        (geldgPeriodicRKStep (Dy i p) hNy (fun y t ↦ b (cellGaussNodeX M i k p) y t)
          numFluxY (αY i p) rk k
          (fun j' ↦ gaussNodalToModal1D (M.cellLeftY j') (M.cellRightY j')
            (fun q' ↦ V i j' p q')) j) q := rfl

/-- Symmetric 2D Strang-split GEL RK DG time step
$\mathcal{S}_{\Delta t} = \mathcal{S}_x(\Delta t / 2) \circ \mathcal{S}_y(\Delta t) \circ
\mathcal{S}_x(\Delta t / 2)$ advancing broken $Q^k$ modal data `Un`. -/
noncomputable def strangSplit2DGELDGStep (M : MeshPartition2D Nx Ny) (hNx : 0 < Nx) (hNy : 0 < Ny)
    (a b : ℝ → ℝ → ℝ → ℝ) (numFluxX numFluxY : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dx₁ Dx₂ : Fin Ny → Fin (k + 1) → DynamicMesh1D Nx)
    (Dy : Fin Nx → Fin (k + 1) → DynamicMesh1D Ny)
    (αX₁ αX₂ : Fin Ny → Fin (k + 1) → Fin Nx → ℝ)
    (αY : Fin Nx → Fin (k + 1) → Fin Ny → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (Un : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ :=
  let V0 := fun i j ↦ qKModalToNodal M i j (Un i j)
  let V1 := strangXSweep2D M hNx a numFluxX Dx₁ αX₁ rk V0
  let V2 := strangYSweep2D M hNy b numFluxY Dy αY rk V1
  let V3 := strangXSweep2D M hNx a numFluxX Dx₂ αX₂ rk V2
  fun i j ↦ qKNodalToModal M i j (V3 i j)

theorem strangSplit2DGELDGStep_def (M : MeshPartition2D Nx Ny) (hNx : 0 < Nx) (hNy : 0 < Ny)
    (a b : ℝ → ℝ → ℝ → ℝ) (numFluxX numFluxY : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dx₁ Dx₂ : Fin Ny → Fin (k + 1) → DynamicMesh1D Nx)
    (Dy : Fin Nx → Fin (k + 1) → DynamicMesh1D Ny)
    (αX₁ αX₂ : Fin Ny → Fin (k + 1) → Fin Nx → ℝ)
    (αY : Fin Nx → Fin (k + 1) → Fin Ny → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (Un : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ) :
    strangSplit2DGELDGStep M hNx hNy a b numFluxX numFluxY Dx₁ Dx₂ Dy αX₁ αX₂ αY rk Un =
      let V0 := fun i j ↦ qKModalToNodal M i j (Un i j)
      let V1 := strangXSweep2D M hNx a numFluxX Dx₁ αX₁ rk V0
      let V2 := strangYSweep2D M hNy b numFluxY Dy αY rk V1
      let V3 := strangXSweep2D M hNx a numFluxX Dx₂ αX₂ rk V2
      fun i j ↦ qKNodalToModal M i j (V3 i j) := rfl

/-- The 1D `x`-sweep `strangXSweep2D` strictly preserves the 2D Gauss-weighted nodal mass. -/
theorem nodalMass2D_strangXSweep2D (M : MeshPartition2D Nx Ny) (hNx : 0 < Nx)
    (a : ℝ → ℝ → ℝ → ℝ) (numFluxX : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dx : Fin Ny → Fin (k + 1) → DynamicMesh1D Nx)
    (αX : Fin Ny → Fin (k + 1) → Fin Nx → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ)
    (hmesh : ∀ j q, (Dx j q).mesh = M.meshX)
    (hvel : ∀ j q, (Dx j q).IsPeriodicVel)
    (hup : ∀ j q i, 0 < (Dx j q).upstreamCellWidth i)
    (hrk : rk.IsRowNormalized)
    (hnode : ∀ r : Fin (s + 1), rk.stageNode r ∈ Icc (0 : ℝ) 1)
    (ha : ∀ y t : ℝ, Function.Periodic (fun x ↦ a x y t) M.meshX.domainLength) :
    nodalMass2D M (strangXSweep2D M hNx a numFluxX Dx αX rk V) = nodalMass2D M V := by
  rw [nodalMass2D_def, nodalMass2D_def, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrot : ∀ f : Fin Nx → Fin (k + 1) → Fin (k + 1) → ℝ,
      (∑ i : Fin Nx, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1), f i p q) =
        ∑ q : Fin (k + 1), ∑ i : Fin Nx, ∑ p : Fin (k + 1), f i p q := fun f ↦ by
    calc (∑ i : Fin Nx, ∑ p : Fin (k + 1), ∑ q : Fin (k + 1), f i p q)
        = ∑ i : Fin Nx, ∑ q : Fin (k + 1), ∑ p : Fin (k + 1), f i p q :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ q : Fin (k + 1), ∑ i : Fin Nx, ∑ p : Fin (k + 1), f i p q := Finset.sum_comm
  rw [hrot, hrot]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let Uin : Fin Nx → Fin (k + 1) → ℝ := fun i ↦
    gaussNodalToModal1D (M.cellLeftX i) (M.cellRightX i) (fun p ↦ V i j p q)
  let Uout : Fin Nx → Fin (k + 1) → ℝ :=
    geldgPeriodicRKStep (Dx j q) hNx (fun x t ↦ a x (cellGaussNodeY M j k q) t)
      numFluxX (αX j q) rk k Uin
  have hcons1d := geldgPeriodicRKStep_mass_conservation (Dx j q) hNx
    (fun x t ↦ a x (cellGaussNodeY M j k q) t) numFluxX (αX j q) rk k Uin
    (hvel j q) (hup j q) hrk hnode (fun t ↦ by
      rw [hmesh j q]; exact ha (cellGaussNodeY M j k q) t)
  simp only [hmesh j q] at hcons1d
  have hlhs : (∑ i : Fin Nx, ∑ p : Fin (k + 1),
      cellGaussWeightX M i k p * cellGaussWeightY M j k q *
        strangXSweep2D M hNx a numFluxX Dx αX rk V i j p q) =
      cellGaussWeightY M j k q *
        ∑ i : Fin Nx, ∫ x in M.meshX.cellLeft i..M.meshX.cellRight i,
          modalEval (M.meshX.cellLeft i) (M.meshX.cellRight i) (Uout i) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ p : Fin (k + 1),
        cellGaussWeightX M i k p * cellGaussWeightY M j k q *
          strangXSweep2D M hNx a numFluxX Dx αX rk V i j p q =
        cellGaussWeightY M j k q *
          (cellGaussWeight (M.cellLeftX i) (M.cellRightX i) k p *
            modalEval (M.cellLeftX i) (M.cellRightX i) (Uout i)
              (cellGaussNode (M.cellLeftX i) (M.cellRightX i) k p)) := fun p ↦ by
      rw [strangXSweep2D_apply, modalToGaussNodal1D_apply, cellGaussWeightX_def]
      change cellGaussWeight (M.cellLeftX i) (M.cellRightX i) k p * cellGaussWeightY M j k q *
        modalEval (M.cellLeftX i) (M.cellRightX i) (Uout i)
          (cellGaussNode (M.cellLeftX i) (M.cellRightX i) k p) = _
      ring
    simp_rw [hterm, ← Finset.mul_sum, sum_cellGaussWeight_modalEval_eq_integral]
    rfl
  have hrhs : (∑ i : Fin Nx, ∑ p : Fin (k + 1),
      cellGaussWeightX M i k p * cellGaussWeightY M j k q * V i j p q) =
      cellGaussWeightY M j k q *
        ∑ i : Fin Nx, ∫ x in M.meshX.cellLeft i..M.meshX.cellRight i,
          modalEval (M.meshX.cellLeft i) (M.meshX.cellRight i) (Uin i) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hterm : ∀ p : Fin (k + 1),
        cellGaussWeightX M i k p * cellGaussWeightY M j k q * V i j p q =
        cellGaussWeightY M j k q *
          (cellGaussWeight (M.cellLeftX i) (M.cellRightX i) k p * V i j p q) := fun p ↦ by
      rw [cellGaussWeightX_def]; ring
    simp_rw [hterm, ← Finset.mul_sum,
      ← cellWidth_mul_gaussNodalToModal1D_zero (M.cellLeftX_lt_cellRightX i) (fun p ↦ V i j p q),
      integral_modalEval (M.meshX.cellLeft_lt_cellRight i), ← M.meshX.cellWidth_def]
    rfl
  rw [hlhs, hrhs, hcons1d]

/-- The 1D `y`-sweep `strangYSweep2D` strictly preserves the 2D Gauss-weighted nodal mass. -/
theorem nodalMass2D_strangYSweep2D (M : MeshPartition2D Nx Ny) (hNy : 0 < Ny)
    (b : ℝ → ℝ → ℝ → ℝ) (numFluxY : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dy : Fin Nx → Fin (k + 1) → DynamicMesh1D Ny)
    (αY : Fin Nx → Fin (k + 1) → Fin Ny → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (V : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ)
    (hmesh : ∀ i p, (Dy i p).mesh = M.meshY)
    (hvel : ∀ i p, (Dy i p).IsPeriodicVel)
    (hup : ∀ i p j, 0 < (Dy i p).upstreamCellWidth j)
    (hrk : rk.IsRowNormalized)
    (hnode : ∀ r : Fin (s + 1), rk.stageNode r ∈ Icc (0 : ℝ) 1)
    (hb : ∀ x t : ℝ, Function.Periodic (fun y ↦ b x y t) M.meshY.domainLength) :
    nodalMass2D M (strangYSweep2D M hNy b numFluxY Dy αY rk V) = nodalMass2D M V := by
  rw [nodalMass2D_def, nodalMass2D_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let Uin : Fin Ny → Fin (k + 1) → ℝ := fun j ↦
    gaussNodalToModal1D (M.cellLeftY j) (M.cellRightY j) (fun q ↦ V i j p q)
  let Uout : Fin Ny → Fin (k + 1) → ℝ :=
    geldgPeriodicRKStep (Dy i p) hNy (fun y t ↦ b (cellGaussNodeX M i k p) y t)
      numFluxY (αY i p) rk k Uin
  have hcons1d := geldgPeriodicRKStep_mass_conservation (Dy i p) hNy
    (fun y t ↦ b (cellGaussNodeX M i k p) y t) numFluxY (αY i p) rk k Uin
    (hvel i p) (hup i p) hrk hnode (fun t ↦ by
      rw [hmesh i p]; exact hb (cellGaussNodeX M i k p) t)
  simp only [hmesh i p] at hcons1d
  have hlhs : (∑ j : Fin Ny, ∑ q : Fin (k + 1),
      cellGaussWeightX M i k p * cellGaussWeightY M j k q *
        strangYSweep2D M hNy b numFluxY Dy αY rk V i j p q) =
      cellGaussWeightX M i k p *
        ∑ j : Fin Ny, ∫ y in M.meshY.cellLeft j..M.meshY.cellRight j,
          modalEval (M.meshY.cellLeft j) (M.meshY.cellRight j) (Uout j) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : ∀ q : Fin (k + 1),
        cellGaussWeightX M i k p * cellGaussWeightY M j k q *
          strangYSweep2D M hNy b numFluxY Dy αY rk V i j p q =
        cellGaussWeightX M i k p *
          (cellGaussWeight (M.cellLeftY j) (M.cellRightY j) k q *
            modalEval (M.cellLeftY j) (M.cellRightY j) (Uout j)
              (cellGaussNode (M.cellLeftY j) (M.cellRightY j) k q)) := fun q ↦ by
      rw [strangYSweep2D_apply, modalToGaussNodal1D_apply, cellGaussWeightY_def]
      change cellGaussWeightX M i k p * cellGaussWeight (M.cellLeftY j) (M.cellRightY j) k q *
        modalEval (M.cellLeftY j) (M.cellRightY j) (Uout j)
          (cellGaussNode (M.cellLeftY j) (M.cellRightY j) k q) = _
      ring
    simp_rw [hterm, ← Finset.mul_sum, sum_cellGaussWeight_modalEval_eq_integral]
    rfl
  have hrhs : (∑ j : Fin Ny, ∑ q : Fin (k + 1),
      cellGaussWeightX M i k p * cellGaussWeightY M j k q * V i j p q) =
      cellGaussWeightX M i k p *
        ∑ j : Fin Ny, ∫ y in M.meshY.cellLeft j..M.meshY.cellRight j,
          modalEval (M.meshY.cellLeft j) (M.meshY.cellRight j) (Uin j) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : ∀ q : Fin (k + 1),
        cellGaussWeightX M i k p * cellGaussWeightY M j k q * V i j p q =
        cellGaussWeightX M i k p *
          (cellGaussWeight (M.cellLeftY j) (M.cellRightY j) k q * V i j p q) := fun q ↦ by
      rw [cellGaussWeightY_def]; ring
    simp_rw [hterm, ← Finset.mul_sum,
      ← cellWidth_mul_gaussNodalToModal1D_zero (M.cellLeftY_lt_cellRightY j) (fun q ↦ V i j p q),
      integral_modalEval (M.meshY.cellLeft_lt_cellRight j), ← M.meshY.cellWidth_def]
    rfl
  rw [hlhs, hrhs, hcons1d]

/-- **Global Periodic Mass Conservation of the 2D $Q^k$ Strang-Split GEL RK DG Scheme**: for every
broken $Q^k$ modal state `Un`, arbitrary polynomial degree `k`, row-normalized Shu–Osher RK scheme
with stage abscissas in $[0, 1]$, spatially periodic velocities $a(\cdot, y, t)$ and
$b(x, \cdot, t)$, periodic line endpoint velocities, and positive upstream cell widths across
both half-step `x`-sweeps and the full-step `y`-sweep,
$\sum_{i, j} \iint_{A_{ij}} u_h^{n+1}(x, y)\,\mathrm{d}y\,\mathrm{d}x =
\sum_{i, j} \iint_{A_{ij}} u_h^n(x, y)\,\mathrm{d}y\,\mathrm{d}x$. -/
theorem strangSplit2DGELDGStep_mass_conservation (M : MeshPartition2D Nx Ny)
    (hNx : 0 < Nx) (hNy : 0 < Ny) (a b : ℝ → ℝ → ℝ → ℝ)
    (numFluxX numFluxY : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dx₁ Dx₂ : Fin Ny → Fin (k + 1) → DynamicMesh1D Nx)
    (Dy : Fin Nx → Fin (k + 1) → DynamicMesh1D Ny)
    (αX₁ αX₂ : Fin Ny → Fin (k + 1) → Fin Nx → ℝ)
    (αY : Fin Nx → Fin (k + 1) → Fin Ny → ℝ) {s : ℕ} (rk : ShuOsherRK s)
    (Un : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ)
    (hmeshX₁ : ∀ j q, (Dx₁ j q).mesh = M.meshX)
    (hmeshX₂ : ∀ j q, (Dx₂ j q).mesh = M.meshX)
    (hmeshY : ∀ i p, (Dy i p).mesh = M.meshY)
    (hvelX₁ : ∀ j q, (Dx₁ j q).IsPeriodicVel)
    (hvelX₂ : ∀ j q, (Dx₂ j q).IsPeriodicVel)
    (hvelY : ∀ i p, (Dy i p).IsPeriodicVel)
    (hupX₁ : ∀ j q i, 0 < (Dx₁ j q).upstreamCellWidth i)
    (hupX₂ : ∀ j q i, 0 < (Dx₂ j q).upstreamCellWidth i)
    (hupY : ∀ i p j, 0 < (Dy i p).upstreamCellWidth j)
    (hrk : rk.IsRowNormalized)
    (hnode : ∀ r : Fin (s + 1), rk.stageNode r ∈ Icc (0 : ℝ) 1)
    (ha : ∀ y t : ℝ, Function.Periodic (fun x ↦ a x y t) M.meshX.domainLength)
    (hb : ∀ x t : ℝ, Function.Periodic (fun y ↦ b x y t) M.meshY.domainLength) :
    totalMass2D M
        (strangSplit2DGELDGStep M hNx hNy a b numFluxX numFluxY Dx₁ Dx₂ Dy αX₁ αX₂ αY rk Un) =
      totalMass2D M Un := by
  rw [strangSplit2DGELDGStep_def]
  dsimp only
  rw [totalMass2D_qKNodalToModal,
    nodalMass2D_strangXSweep2D M hNx a numFluxX Dx₂ αX₂ rk _ hmeshX₂ hvelX₂ hupX₂ hrk hnode ha,
    nodalMass2D_strangYSweep2D M hNy b numFluxY Dy αY rk _ hmeshY hvelY hupY hrk hnode hb,
    nodalMass2D_strangXSweep2D M hNx a numFluxX Dx₁ αX₁ rk _ hmeshX₁ hvelX₁ hupX₁ hrk hnode ha,
    nodalMass2D_qKModalToNodal]

/-- Specialization of `strangSplit2DGELDGStep_mass_conservation` to the third-order SSP
Runge–Kutta scheme `sspRK3ShuOsher`. -/
theorem strangSplit2DGELDGStep_mass_conservation_sspRK3 (M : MeshPartition2D Nx Ny)
    (hNx : 0 < Nx) (hNy : 0 < Ny) (a b : ℝ → ℝ → ℝ → ℝ)
    (numFluxX numFluxY : ℝ → ℝ → ℝ → ℝ → ℝ) {k : ℕ}
    (Dx₁ Dx₂ : Fin Ny → Fin (k + 1) → DynamicMesh1D Nx)
    (Dy : Fin Nx → Fin (k + 1) → DynamicMesh1D Ny)
    (αX₁ αX₂ : Fin Ny → Fin (k + 1) → Fin Nx → ℝ)
    (αY : Fin Nx → Fin (k + 1) → Fin Ny → ℝ)
    (Un : Fin Nx → Fin Ny → Fin (k + 1) → Fin (k + 1) → ℝ)
    (hmeshX₁ : ∀ j q, (Dx₁ j q).mesh = M.meshX)
    (hmeshX₂ : ∀ j q, (Dx₂ j q).mesh = M.meshX)
    (hmeshY : ∀ i p, (Dy i p).mesh = M.meshY)
    (hvelX₁ : ∀ j q, (Dx₁ j q).IsPeriodicVel)
    (hvelX₂ : ∀ j q, (Dx₂ j q).IsPeriodicVel)
    (hvelY : ∀ i p, (Dy i p).IsPeriodicVel)
    (hupX₁ : ∀ j q i, 0 < (Dx₁ j q).upstreamCellWidth i)
    (hupX₂ : ∀ j q i, 0 < (Dx₂ j q).upstreamCellWidth i)
    (hupY : ∀ i p j, 0 < (Dy i p).upstreamCellWidth j)
    (ha : ∀ y t : ℝ, Function.Periodic (fun x ↦ a x y t) M.meshX.domainLength)
    (hb : ∀ x t : ℝ, Function.Periodic (fun y ↦ b x y t) M.meshY.domainLength) :
    totalMass2D M (strangSplit2DGELDGStep M hNx hNy a b numFluxX numFluxY
        Dx₁ Dx₂ Dy αX₁ αX₂ αY sspRK3ShuOsher Un) =
      totalMass2D M Un :=
  strangSplit2DGELDGStep_mass_conservation M hNx hNy a b numFluxX numFluxY
    Dx₁ Dx₂ Dy αX₁ αX₂ αY sspRK3ShuOsher Un hmeshX₁ hmeshX₂ hmeshY
    hvelX₁ hvelX₂ hvelY hupX₁ hupX₂ hupY
    isStageTimeConsistent_sspRK3ShuOsher.1 stageNode_mem_Icc_sspRK3ShuOsher ha hb

end StrangSplitting2D

/-! ### 5. Swirling deformation flow periodicity and concrete $Q^1$ witness -/

section SwirlingWitness

/-- The horizontal swirling deformation velocity `swirlingVelX T x y t` is `2π`-periodic in `x`. -/
theorem swirlingVelX_periodic_x (T y t : ℝ) :
    Function.Periodic (fun x ↦ swirlingVelX T x y t) (2 * Real.pi) := fun x ↦ by
  dsimp only
  rw [swirlingVelX_apply, swirlingVelX_apply,
    show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.cos_add_pi, neg_sq]

/-- The vertical swirling deformation velocity `swirlingVelY T x y t` is `2π`-periodic in `y`. -/
theorem swirlingVelY_periodic_y (T x t : ℝ) :
    Function.Periodic (fun y ↦ swirlingVelY T x y t) (2 * Real.pi) := fun y ↦ by
  dsimp only
  rw [swirlingVelY_apply, swirlingVelY_apply,
    show (y + 2 * Real.pi) / 2 = y / 2 + Real.pi by ring, Real.cos_add_pi, neg_sq]

private lemma abs_swirlingVelX_le_pi (T x y t : ℝ) : |swirlingVelX T x y t| ≤ Real.pi := by
  rw [swirlingVelX_apply, swirlingTimeFactor_apply, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_pow, abs_of_pos Real.pi_pos]
  have h1 : |Real.cos (x / 2)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
  have h3 : |Real.cos (Real.pi * t / T)| ≤ 1 := Real.abs_cos_le_one _
  have h12 : |Real.cos (x / 2)| ^ 2 * |Real.sin y| ≤ 1 := by
    nlinarith [abs_nonneg (Real.sin y)]
  have h123 : |Real.cos (x / 2)| ^ 2 * |Real.sin y| * |Real.cos (Real.pi * t / T)| ≤ 1 := by
    nlinarith [abs_nonneg (Real.cos (Real.pi * t / T))]
  nlinarith [Real.pi_pos]

private lemma abs_swirlingVelY_le_pi (T x y t : ℝ) : |swirlingVelY T x y t| ≤ Real.pi := by
  rw [swirlingVelY_apply, swirlingTimeFactor_apply, abs_mul, abs_mul, abs_mul,
    abs_pow, abs_of_pos Real.pi_pos]
  have h1 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  have h2 : |Real.cos (y / 2)| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have h3 : |Real.cos (Real.pi * t / T)| ≤ 1 := Real.abs_cos_le_one _
  have h12 : |Real.sin x| * |Real.cos (y / 2)| ^ 2 ≤ 1 := by
    nlinarith [abs_nonneg (Real.sin x)]
  have h123 : |Real.sin x| * |Real.cos (y / 2)| ^ 2 * |Real.cos (Real.pi * t / T)| ≤ 1 := by
    nlinarith [abs_nonneg (Real.cos (Real.pi * t / T))]
  nlinarith [Real.pi_pos]

/-- Uniform $2 \times 2$ periodic rectangular mesh on $[-\pi, \pi]^2$. -/
noncomputable def witnessSwirlingMesh2D : MeshPartition2D 2 2 :=
  MeshPartition2D.uniform (-Real.pi) Real.pi (-Real.pi) Real.pi 2 2
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by decide) (by decide)

/-- First half-step (`[0, 1 / 10]`) dynamic `x`-mesh along Gauss line `(j, q)` for the swirling
deformation flow (`T = 3 / 2`). -/
noncomputable def witnessSwirlingDynMeshX1 (j : Fin 2) (q : Fin 2) : DynamicMesh1D 2 where
  mesh := witnessSwirlingMesh2D.meshX
  tStart := 0
  tEnd := 1 / 10
  ht := by norm_num
  interfaceVel r :=
    swirlingVelX (3 / 2) (witnessSwirlingMesh2D.meshX.node r)
      (cellGaussNodeY witnessSwirlingMesh2D j 1 q) (1 / 20)

/-- Full-step (`[0, 1 / 5]`) dynamic `y`-mesh along Gauss line `(i, p)` for the swirling
deformation flow (`T = 3 / 2`). -/
noncomputable def witnessSwirlingDynMeshY (i : Fin 2) (p : Fin 2) : DynamicMesh1D 2 where
  mesh := witnessSwirlingMesh2D.meshY
  tStart := 0
  tEnd := 1 / 5
  ht := by norm_num
  interfaceVel r :=
    swirlingVelY (3 / 2) (cellGaussNodeX witnessSwirlingMesh2D i 1 p)
      (witnessSwirlingMesh2D.meshY.node r) (1 / 10)

/-- Second half-step (`[1 / 10, 1 / 5]`) dynamic `x`-mesh along Gauss line `(j, q)` for the
swirling deformation flow (`T = 3 / 2`). -/
noncomputable def witnessSwirlingDynMeshX2 (j : Fin 2) (q : Fin 2) : DynamicMesh1D 2 where
  mesh := witnessSwirlingMesh2D.meshX
  tStart := 1 / 10
  tEnd := 1 / 5
  ht := by norm_num
  interfaceVel r :=
    swirlingVelX (3 / 2) (witnessSwirlingMesh2D.meshX.node r)
      (cellGaussNodeY witnessSwirlingMesh2D j 1 q) (3 / 20)

/-- Concrete non-degenerate $N_x = N_y = 2$, $Q^1$ (`k = 1`), `sspRK3ShuOsher` 2D Strang-split
GEL RK DG witness for the swirling deformation flow on $[-\pi, \pi]^2$ ($T = 3 / 2$,
$\Delta t = 1 / 5$), verifying periodic endpoint velocities, positive upstream cell widths across
all horizontal and vertical Gauss lines, and exact conserved 2D mass $12\pi^2$. -/
theorem strangSplit2DGELDGStep_swirling_q1_witness :
    let M := witnessSwirlingMesh2D
    let a : ℝ → ℝ → ℝ → ℝ := swirlingVelX (3 / 2)
    let b : ℝ → ℝ → ℝ → ℝ := swirlingVelY (3 / 2)
    let numFlux : ℝ → ℝ → ℝ → ℝ → ℝ :=
      fun aVal νVal uM uP ↦ relLaxFriedrichsFlux aVal νVal 4 uM uP
    let αX : Fin 2 → Fin 2 → Fin 2 → ℝ := fun j q i ↦
      swirlingVelX (3 / 2) (M.meshX.cellCenter i) (cellGaussNodeY M j 1 q) (1 / 10)
    let αY : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i p j ↦
      swirlingVelY (3 / 2) (cellGaussNodeX M i 1 p) (M.meshY.cellCenter j) (1 / 10)
    let Un : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j p q ↦
      (((i.val + 1) + (j.val + 1) : ℕ) : ℝ) / (((p.val + 1) * (q.val + 1) : ℕ) : ℝ)
    (∀ j q, (witnessSwirlingDynMeshX1 j q).IsPeriodicVel) ∧
      (∀ j q, (witnessSwirlingDynMeshX2 j q).IsPeriodicVel) ∧
      (∀ i p, (witnessSwirlingDynMeshY i p).IsPeriodicVel) ∧
      (∀ j q i, 0 < (witnessSwirlingDynMeshX1 j q).upstreamCellWidth i) ∧
      (∀ j q i, 0 < (witnessSwirlingDynMeshX2 j q).upstreamCellWidth i) ∧
      (∀ i p j, 0 < (witnessSwirlingDynMeshY i p).upstreamCellWidth j) ∧
      totalMass2D M (strangSplit2DGELDGStep M (by decide) (by decide) a b numFlux numFlux
        witnessSwirlingDynMeshX1 witnessSwirlingDynMeshX2 witnessSwirlingDynMeshY
        αX αX αY sspRK3ShuOsher Un) = 12 * Real.pi ^ 2 := by
  intro M a b numFlux αX αY Un
  have hcwX : ∀ i : Fin 2, M.meshX.cellWidth i = Real.pi := fun i ↦ by
    change (MeshPartition1D.uniform (-Real.pi) Real.pi 2
      (by linarith [Real.pi_pos]) (by decide)).cellWidth i = Real.pi
    rw [MeshPartition1D.uniform_cellWidth]; ring
  have hcwY : ∀ j : Fin 2, M.meshY.cellWidth j = Real.pi := fun j ↦ by
    change (MeshPartition1D.uniform (-Real.pi) Real.pi 2
      (by linarith [Real.pi_pos]) (by decide)).cellWidth j = Real.pi
    rw [MeshPartition1D.uniform_cellWidth]; ring
  have hnode0 : M.meshX.node 0 = -Real.pi := by
    change (MeshPartition1D.uniform (-Real.pi) Real.pi 2
      (by linarith [Real.pi_pos]) (by decide)).node 0 = -Real.pi
    simp [MeshPartition1D.uniform_node]
  have hnode2 : M.meshX.node (Fin.last 2) = Real.pi := by
    change (MeshPartition1D.uniform (-Real.pi) Real.pi 2
      (by linarith [Real.pi_pos]) (by decide)).node (Fin.last 2) = Real.pi
    simp [MeshPartition1D.uniform_node]; ring
  have hvelX₁ : ∀ j q, (witnessSwirlingDynMeshX1 j q).IsPeriodicVel := fun j q ↦ by
    rw [DynamicMesh1D.isPeriodicVel_iff]
    change swirlingVelX (3 / 2) (M.meshX.node 0) (cellGaussNodeY M j 1 q) (1 / 20) =
      swirlingVelX (3 / 2) (M.meshX.node (Fin.last 2)) (cellGaussNodeY M j 1 q) (1 / 20)
    rw [hnode0, hnode2]; simp
  have hvelX₂ : ∀ j q, (witnessSwirlingDynMeshX2 j q).IsPeriodicVel := fun j q ↦ by
    rw [DynamicMesh1D.isPeriodicVel_iff]
    change swirlingVelX (3 / 2) (M.meshX.node 0) (cellGaussNodeY M j 1 q) (3 / 20) =
      swirlingVelX (3 / 2) (M.meshX.node (Fin.last 2)) (cellGaussNodeY M j 1 q) (3 / 20)
    rw [hnode0, hnode2]; simp
  have hvelY : ∀ i p, (witnessSwirlingDynMeshY i p).IsPeriodicVel := fun i p ↦ by
    rw [DynamicMesh1D.isPeriodicVel_iff]
    change swirlingVelY (3 / 2) (cellGaussNodeX M i 1 p) (M.meshX.node 0) (1 / 10) =
      swirlingVelY (3 / 2) (cellGaussNodeX M i 1 p) (M.meshX.node (Fin.last 2)) (1 / 10)
    rw [hnode0, hnode2]; simp
  have hupX₁ : ∀ j q i, 0 < (witnessSwirlingDynMeshX1 j q).upstreamCellWidth i := fun j q i ↦ by
    rw [(witnessSwirlingDynMeshX1 j q).upstreamCellWidth_eq]
    have hm : (witnessSwirlingDynMeshX1 j q).mesh.cellWidth i = Real.pi := hcwX i
    have hdt : (witnessSwirlingDynMeshX1 j q).dt = 1 / 10 := by
      rw [(witnessSwirlingDynMeshX1 j q).dt_def]; change (1 / 10 : ℝ) - 0 = 1 / 10; ring
    have hvL := (abs_le.mp (abs_swirlingVelX_le_pi (3 / 2)
      (witnessSwirlingMesh2D.meshX.node i.castSucc)
      (cellGaussNodeY witnessSwirlingMesh2D j 1 q) (1 / 20))).1
    have hvR := (abs_le.mp (abs_swirlingVelX_le_pi (3 / 2)
      (witnessSwirlingMesh2D.meshX.node i.succ)
      (cellGaussNodeY witnessSwirlingMesh2D j 1 q) (1 / 20))).2
    rw [hm, hdt]
    change 0 < Real.pi + (swirlingVelX (3 / 2) _ _ _ - swirlingVelX (3 / 2) _ _ _) * (1 / 10)
    linarith [Real.pi_pos]
  have hupX₂ : ∀ j q i, 0 < (witnessSwirlingDynMeshX2 j q).upstreamCellWidth i := fun j q i ↦ by
    rw [(witnessSwirlingDynMeshX2 j q).upstreamCellWidth_eq]
    have hm : (witnessSwirlingDynMeshX2 j q).mesh.cellWidth i = Real.pi := hcwX i
    have hdt : (witnessSwirlingDynMeshX2 j q).dt = 1 / 10 := by
      rw [(witnessSwirlingDynMeshX2 j q).dt_def]; change (1 / 5 : ℝ) - 1 / 10 = 1 / 10; ring
    have hvL := (abs_le.mp (abs_swirlingVelX_le_pi (3 / 2)
      (witnessSwirlingMesh2D.meshX.node i.castSucc)
      (cellGaussNodeY witnessSwirlingMesh2D j 1 q) (3 / 20))).1
    have hvR := (abs_le.mp (abs_swirlingVelX_le_pi (3 / 2)
      (witnessSwirlingMesh2D.meshX.node i.succ)
      (cellGaussNodeY witnessSwirlingMesh2D j 1 q) (3 / 20))).2
    rw [hm, hdt]
    change 0 < Real.pi + (swirlingVelX (3 / 2) _ _ _ - swirlingVelX (3 / 2) _ _ _) * (1 / 10)
    linarith [Real.pi_pos]
  have hupY : ∀ i p j, 0 < (witnessSwirlingDynMeshY i p).upstreamCellWidth j := fun i p j ↦ by
    rw [(witnessSwirlingDynMeshY i p).upstreamCellWidth_eq]
    have hm : (witnessSwirlingDynMeshY i p).mesh.cellWidth j = Real.pi := hcwY j
    have hdt : (witnessSwirlingDynMeshY i p).dt = 1 / 5 := by
      rw [(witnessSwirlingDynMeshY i p).dt_def]; change (1 / 5 : ℝ) - 0 = 1 / 5; ring
    have hvL := (abs_le.mp (abs_swirlingVelY_le_pi (3 / 2)
      (cellGaussNodeX witnessSwirlingMesh2D i 1 p)
      (witnessSwirlingMesh2D.meshY.node j.castSucc) (1 / 10))).1
    have hvR := (abs_le.mp (abs_swirlingVelY_le_pi (3 / 2)
      (cellGaussNodeX witnessSwirlingMesh2D i 1 p)
      (witnessSwirlingMesh2D.meshY.node j.succ) (1 / 10))).2
    rw [hm, hdt]
    change 0 < Real.pi + (swirlingVelY (3 / 2) _ _ _ - swirlingVelY (3 / 2) _ _ _) * (1 / 5)
    linarith [Real.pi_pos]
  have ha : ∀ y t : ℝ, Function.Periodic (fun x ↦ a x y t) M.meshX.domainLength := fun y t ↦ by
    have hlen : M.meshX.domainLength = 2 * Real.pi := by
      change (MeshPartition1D.uniform (-Real.pi) Real.pi 2
        (by linarith [Real.pi_pos]) (by decide)).domainLength = 2 * Real.pi
      rw [MeshPartition1D.uniform_domainLength]; ring
    rw [hlen]; exact swirlingVelX_periodic_x (3 / 2) y t
  have hb : ∀ x t : ℝ, Function.Periodic (fun y ↦ b x y t) M.meshY.domainLength := fun x t ↦ by
    have hlen : M.meshY.domainLength = 2 * Real.pi := by
      change (MeshPartition1D.uniform (-Real.pi) Real.pi 2
        (by linarith [Real.pi_pos]) (by decide)).domainLength = 2 * Real.pi
      rw [MeshPartition1D.uniform_domainLength]; ring
    rw [hlen]; exact swirlingVelY_periodic_y (3 / 2) x t
  refine ⟨hvelX₁, hvelX₂, hvelY, hupX₁, hupX₂, hupY, ?_⟩
  rw [strangSplit2DGELDGStep_mass_conservation_sspRK3 M (by decide) (by decide) a b numFlux numFlux
    witnessSwirlingDynMeshX1 witnessSwirlingDynMeshX2 witnessSwirlingDynMeshY
    αX αX αY Un (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    hvelX₁ hvelX₂ hvelY hupX₁ hupX₂ hupY ha hb, totalMass2D_eq_sum]
  have hcell : ∀ (i j : Fin 2), M.cellArea i j * Un i j 0 0 =
      Real.pi ^ 2 * (((i.val + 1) + (j.val + 1) : ℕ) : ℝ) := fun i j ↦ by
    rw [M.cellArea_def, M.cellWidthX_def, M.cellWidthY_def, hcwX i, hcwY j]
    simp only [Un, Fin.val_zero, zero_add, mul_one, Nat.cast_one, div_one]
    ring
  simp_rw [hcell, Fin.sum_univ_two]
  norm_num; ring

end SwirlingWitness

end Papers.arxiv_2102_11383
