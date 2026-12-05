module
/-
Source paper attribution (adapted work):
Authors: Daewa Kim and Annalisa Quaini.
Title: "A kinetic theory approach to model crowd dynamics with disease contagion",
arXiv:2103.15151 (arXiv:2103.15151v2), https://arxiv.org/abs/2103.15151.
Copyright (c) 2021 Daewa Kim and Annalisa Quaini, retained under CC BY 4.0:
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Full Discretization and Narrow-Corridor Benchmarks for 1D Kinetic Contagion

Full space-time discretization and narrow-corridor numerical-benchmark theory for the
one-dimensional kinetic crowd-contagion transport equation of Kim and Quaini
(`arXiv:2103.15151v2`, Sections 3.1 and 3.2):

1. **Two-dimensional $(x, q)$ uniform mesh and CFL condition**: primal nodes `contagionNodeX`,
   `contagionNodeQ`, staggered half-nodes `contagionHalfX`, `contagionHalfQ` aligned with
   `NumericalAnalysis.FiniteVolume`, subinterval lengths, midpoint identities, exact 2D primal and
   dual cell partitions of $[0, D] \times [0, 1]$ when $N_x\,\Delta x = D$ and $N_q\,\Delta q = 1$,
   `SatisfiesContagionCFL`, and the maximal admissible step selector `contagionCFLStep`.
2. **Semi-discrete first-order upwind and forward-Euler schemes**: numerical fluxes
   `contagionFluxX` and `contagionFluxQ`, semi-discrete operator `contagionSemiDiscreteRHS`,
   `IsSemiDiscreteUpwindSolution`, and forward-Euler update `contagionEulerStep`, with three-point
   upwind stencil weights, discrete telescoping and macroscopic conservation laws, corridor outflow
   mass non-increase, positivity and monotonicity under CFL budgets, and quantitative
   $O(\Delta x + \Delta q)$ first-order consistency on $C^2$ densities.
3. **Narrow-corridor benchmarks (`IC1`, `IC2`, `IC1-bis`, `IC2-bis`)**: CFL and positivity
   verification for all four Section 3.2 regimes, initial sickness profiles `corridorIC1Profile`
   and `corridorIC2Profile`, two-point mixture expectation `corridorICBisMean`, continuum
   Cauchy-kernel surrounding sickness `corridorQStar`, closed-form $\arctan$ kernel integration,
   midpoint symmetry across $x = 5$, and strict pointwise ordering
   $0 < q^*_{\mathrm{IC2}}(x) < q^*_{\mathrm{IC1}}(x) < 1$ for all $x \in \mathbb{R}$ and $R > 0$.

## Main declarations

- `contagionNodeX`, `contagionHalfX`,
  `contagionNodeQ`, `contagionHalfQ`,
  `biUnion_cells_contagionNode_eq_Icc_prod`,
  `biUnion_dualCells_contagionHalf_eq_Icc_prod`,
  `not_mem_biUnion_contagionHalfQ_one_to_Nq`.
- `SatisfiesContagionCFL`, `contagionCFLStep`.
- `contagionFluxX`, `contagionFluxQ`,
  `contagionSemiDiscreteRHS`, `IsSemiDiscreteUpwindSolution`,
  `contagionEulerStep`, `contagionEulerStep_eq_stencil`,
  `sum_contagionFluxQ_sub_telescoping`,
  `sum_contagionSemiDiscreteRHS_q`, `sum_contagionEulerStep_Icc`,
  `contagionEulerStep_nonneg`, `contagionEulerStep_mono`,
  `abs_backwardDiff_sub_deriv_le`,
  `abs_contagionSemiDiscreteRHS_sub_pde_le`.
- `corridor_all_four_regimes_positivity_budget`,
  `corridorIC1Profile`, `corridorIC2Profile`,
  `corridorICBisMean`, `corridorQStar`,
  `integral_corridorKernel_eq_arctan`,
  `integral_corridorKernel_pos`,
  `corridorQStar_IC1_symm`, `corridorQStar_IC2_symm`,
  `corridorQStar_IC2_pos`, `corridorQStar_IC2_lt_IC1`,
  `corridorQStar_IC1_lt_one`.

## Source correspondence

- `arXiv:2103.15151v2`, Section 3.1:
  - `\label{eq:x_p}` and $q$-partition / CFL condition: `contagionNodeX`, `contagionHalfX`,
    `contagionNodeQ`, `contagionHalfQ`, `contagionHalfQ_sub_pred`,
    `biUnion_cells_contagionNode_eq_Icc_prod`, `biUnion_dualCells_contagionHalf_eq_Icc_prod`,
    `not_mem_biUnion_contagionHalfQ_one_to_Nq`,
    `SatisfiesContagionCFL`, `contagionCFLStep`.
  - `\label{eq:disease_modified}` and forward-Euler update: `contagionFluxX`, `contagionFluxQ`,
    `contagionSemiDiscreteRHS`, `IsSemiDiscreteUpwindSolution`, `contagionEulerStep`,
    `contagionEulerStep_eq_sub`, `contagionEulerStep_eq_stencil`,
    `sum_contagionFluxQ_sub_telescoping`, `sum_contagionSemiDiscreteRHS_q`,
    `sum_contagionEulerStep_Icc`, `contagionEulerStep_nonneg`,
    `abs_contagionSemiDiscreteRHS_sub_pde_le`.
- `arXiv:2103.15151v2`, Section 3.2:
  - Narrow-corridor CFL and positivity verification, `corridorIC1Profile`, `corridorIC2Profile`,
    `corridorICBisMean`, `corridorQStar`, `integral_corridorKernel_eq_arctan`, midpoint symmetry,
    and strict exposure dominance between `IC2` and `IC1`.

## Formalization Notes

- Section 3.1 (`crowd_dynamics_v2.tex` lines 1047–1050) writes that the dual intervals
  $[q_{l - 1/2}, q_{l + 1/2}]$ for $l \in \{1, \dots, N_q\}$ with $q_l = l\,\Delta q$ partition
  $[0, 1]$; `not_mem_biUnion_contagionHalfQ_one_to_Nq` disproves this literal index range (omitting
  $0$ and overshooting $1$ to $1 + \Delta q / 2$), while
  `biUnion_dualCells_contagionHalf_eq_Icc_prod` repairs it by including $l = 0$ and clipping to
  $[0, 1]$ (`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2103_15151

/-! ### 1. 2D $(x, q)$ Uniform Mesh and CFL Condition -/

section UniformMesh

/-- Primal spatial mesh node $x_p = p\,\Delta x$ for step width `dx` and integer index `p`. -/
def contagionNodeX (dx : ℝ) (p : ℤ) : ℝ := (p : ℝ) * dx

/-- Staggered spatial half-node $x_{p + 1/2} = (p + 1/2)\,\Delta x$. -/
noncomputable def contagionHalfX (dx : ℝ) (p : ℤ) : ℝ := ((p : ℝ) + 1 / 2) * dx

/-- Primal exposure mesh node $q_l = l\,\Delta q$ for step width `dq` and integer index `l`. -/
def contagionNodeQ (dq : ℝ) (l : ℤ) : ℝ := (l : ℝ) * dq

/-- Staggered exposure half-node $q_{l + 1/2} = (l + 1/2)\,\Delta q$. -/
noncomputable def contagionHalfQ (dq : ℝ) (l : ℤ) : ℝ := ((l : ℝ) + 1 / 2) * dq

theorem contagionNodeX_def (dx : ℝ) (p : ℤ) : contagionNodeX dx p = (p : ℝ) * dx := rfl
theorem contagionHalfX_def (dx : ℝ) (p : ℤ) : contagionHalfX dx p = ((p : ℝ) + 1 / 2) * dx := rfl
theorem contagionNodeQ_def (dq : ℝ) (l : ℤ) : contagionNodeQ dq l = (l : ℝ) * dq := rfl
theorem contagionHalfQ_def (dq : ℝ) (l : ℤ) : contagionHalfQ dq l = ((l : ℝ) + 1 / 2) * dq := rfl

/-- Alignment of `contagionNodeX` with 1D finite-volume `cellCenter`. -/
theorem contagionNodeX_eq_cellCenter (dx : ℝ) (p : ℤ) :
    contagionNodeX dx p = NumericalAnalysis.FiniteVolume.cellCenter dx p := rfl

/-- Alignment of `contagionHalfX` with 1D finite-volume `cellRightEdge`. -/
theorem contagionHalfX_eq_cellRightEdge (dx : ℝ) (p : ℤ) :
    contagionHalfX dx p = NumericalAnalysis.FiniteVolume.cellRightEdge dx p := rfl

/-- Alignment of `contagionNodeQ` with 1D finite-volume `cellCenter`. -/
theorem contagionNodeQ_eq_cellCenter (dq : ℝ) (l : ℤ) :
    contagionNodeQ dq l = NumericalAnalysis.FiniteVolume.cellCenter dq l := rfl

/-- Alignment of `contagionHalfQ` with 1D finite-volume `cellRightEdge`. -/
theorem contagionHalfQ_eq_cellRightEdge (dq : ℝ) (l : ℤ) :
    contagionHalfQ dq l = NumericalAnalysis.FiniteVolume.cellRightEdge dq l := rfl

/-- Alignment of the shifted half-node $x_{p - 1/2}$ with `cellLeftEdge`. -/
theorem contagionHalfX_pred_eq_cellLeftEdge (dx : ℝ) (p : ℤ) :
    contagionHalfX dx (p - 1) = NumericalAnalysis.FiniteVolume.cellLeftEdge dx p := by
  rw [contagionHalfX_def, NumericalAnalysis.FiniteVolume.cellLeftEdge_def, Int.cast_sub,
    Int.cast_one]; ring

/-- Alignment of the shifted half-node $q_{l - 1/2}$ with `cellLeftEdge`. -/
theorem contagionHalfQ_pred_eq_cellLeftEdge (dq : ℝ) (l : ℤ) :
    contagionHalfQ dq (l - 1) = NumericalAnalysis.FiniteVolume.cellLeftEdge dq l := by
  rw [contagionHalfQ_def, NumericalAnalysis.FiniteVolume.cellLeftEdge_def, Int.cast_sub,
    Int.cast_one]; ring

@[simp, grind =]
theorem contagionNodeX_zero (dx : ℝ) : contagionNodeX dx 0 = 0 := by simp [contagionNodeX]

@[simp, grind =]
theorem contagionNodeQ_zero (dq : ℝ) : contagionNodeQ dq 0 = 0 := by simp [contagionNodeQ]

/-- Half-node shift identity $x_{p + 1/2} = x_p + \Delta x / 2$. -/
theorem contagionHalfX_eq_add_half (dx : ℝ) (p : ℤ) :
    contagionHalfX dx p = contagionNodeX dx p + dx / 2 := by
  rw [contagionHalfX_def, contagionNodeX_def]; ring

/-- Half-node shift identity $q_{l + 1/2} = q_l + \Delta q / 2$. -/
theorem contagionHalfQ_eq_add_half (dq : ℝ) (l : ℤ) :
    contagionHalfQ dq l = contagionNodeQ dq l + dq / 2 := by
  rw [contagionHalfQ_def, contagionNodeQ_def]; ring

@[simp, grind =]
theorem contagionNodeX_succ_sub (dx : ℝ) (p : ℤ) :
    contagionNodeX dx (p + 1) - contagionNodeX dx p = dx := by
  rw [contagionNodeX_def, contagionNodeX_def, Int.cast_add, Int.cast_one]; ring

@[simp, grind =]
theorem contagionNodeQ_succ_sub (dq : ℝ) (l : ℤ) :
    contagionNodeQ dq (l + 1) - contagionNodeQ dq l = dq := by
  rw [contagionNodeQ_def, contagionNodeQ_def, Int.cast_add, Int.cast_one]; ring

@[simp, grind =]
theorem contagionNodeX_sub_pred (dx : ℝ) (p : ℤ) :
    contagionNodeX dx p - contagionNodeX dx (p - 1) = dx := by
  rw [contagionNodeX_def, contagionNodeX_def, Int.cast_sub, Int.cast_one]; ring

@[simp, grind =]
theorem contagionNodeQ_sub_pred (dq : ℝ) (l : ℤ) :
    contagionNodeQ dq l - contagionNodeQ dq (l - 1) = dq := by
  rw [contagionNodeQ_def, contagionNodeQ_def, Int.cast_sub, Int.cast_one]; ring

/-- Uniform spatial subinterval length $x_{p + 1/2} - x_{p - 1/2} = \Delta x$. -/
@[simp, grind =]
theorem contagionHalfX_sub_pred (dx : ℝ) (p : ℤ) :
    contagionHalfX dx p - contagionHalfX dx (p - 1) = dx := by
  rw [contagionHalfX_def, contagionHalfX_def, Int.cast_sub, Int.cast_one]; ring

/-- Uniform exposure subinterval length $q_{l + 1/2} - q_{l - 1/2} = \Delta q$. -/
@[simp, grind =]
theorem contagionHalfQ_sub_pred (dq : ℝ) (l : ℤ) :
    contagionHalfQ dq l - contagionHalfQ dq (l - 1) = dq := by
  rw [contagionHalfQ_def, contagionHalfQ_def, Int.cast_sub, Int.cast_one]; ring

/-- Primal node $x_p$ is the arithmetic midpoint of $x_{p - 1/2}$ and $x_{p + 1/2}$. -/
theorem contagionNodeX_eq_midpoint (dx : ℝ) (p : ℤ) :
    contagionNodeX dx p = (contagionHalfX dx (p - 1) + contagionHalfX dx p) / 2 := by
  rw [contagionNodeX_def, contagionHalfX_def, contagionHalfX_def, Int.cast_sub, Int.cast_one]; ring

/-- Primal node $q_l$ is the arithmetic midpoint of $q_{l - 1/2}$ and $q_{l + 1/2}$. -/
theorem contagionNodeQ_eq_midpoint (dq : ℝ) (l : ℤ) :
    contagionNodeQ dq l = (contagionHalfQ dq (l - 1) + contagionHalfQ dq l) / 2 := by
  rw [contagionNodeQ_def, contagionHalfQ_def, contagionHalfQ_def, Int.cast_sub, Int.cast_one]; ring

/-- Staggered node $x_{p + 1/2}$ is the arithmetic midpoint of $x_p$ and $x_{p + 1}$. -/
theorem contagionHalfX_eq_midpoint_nodes (dx : ℝ) (p : ℤ) :
    contagionHalfX dx p = (contagionNodeX dx p + contagionNodeX dx (p + 1)) / 2 := by
  rw [contagionHalfX_def, contagionNodeX_def, contagionNodeX_def, Int.cast_add, Int.cast_one]; ring

/-- Staggered node $q_{l + 1/2}$ is the arithmetic midpoint of $q_l$ and $q_{l + 1}$. -/
theorem contagionHalfQ_eq_midpoint_nodes (dq : ℝ) (l : ℤ) :
    contagionHalfQ dq l = (contagionNodeQ dq l + contagionNodeQ dq (l + 1)) / 2 := by
  rw [contagionHalfQ_def, contagionNodeQ_def, contagionNodeQ_def, Int.cast_add, Int.cast_one]; ring

/-- Nonnegativity of $q_{l + 1/2}$ for $\Delta q \ge 0$ and $l \ge 0$. -/
theorem contagionHalfQ_nonneg {dq : ℝ} {l : ℤ} (hdq : 0 ≤ dq) (hl : 0 ≤ l) :
    0 ≤ contagionHalfQ dq l := by
  rw [contagionHalfQ_def]
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  exact mul_nonneg (by linarith) hdq

private lemma biUnion_Icc_nodes_eq_Icc {N : ℕ} {h L : ℝ} (hN : 1 ≤ N) (hh : 0 ≤ h)
    (hL : (N : ℝ) * h = L) :
    (⋃ k ∈ Finset.Ico (0 : ℤ) (N : ℤ), Set.Icc ((k : ℝ) * h) (((k + 1 : ℤ) : ℝ) * h)) =
      Set.Icc 0 L := by
  ext z
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Icc]
  constructor
  · rintro ⟨k, ⟨hk0, hkN⟩, hlo, hhi⟩
    have hk0' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hk1' : ((k + 1 : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k + 1 ≤ (N : ℤ) by omega)
    exact ⟨le_trans (mul_nonneg hk0' hh) hlo,
      hhi.trans ((mul_le_mul_of_nonneg_right hk1' hh).trans_eq hL)⟩
  · rintro ⟨hz0, hzL⟩
    rcases eq_or_lt_of_le hh with rfl | hh_pos
    · refine ⟨0, ⟨le_rfl, by omega⟩, by simpa using hz0, ?_⟩
      simpa [mul_zero] using hzL.trans_eq hL.symm
    · by_cases hz_top : z = L
      · refine ⟨(N : ℤ) - 1, ⟨by omega, by omega⟩, ?_, ?_⟩
        · rw [hz_top, ← hL, Int.cast_sub, Int.cast_natCast, Int.cast_one]; nlinarith
        · rw [hz_top, ← hL, sub_add_cancel, Int.cast_natCast]
      · have hz_lt : z < (N : ℝ) * h := lt_of_le_of_ne (hzL.trans_eq hL.symm) (by rwa [hL])
        refine ⟨⌊z / h⌋, ⟨Int.floor_nonneg.mpr (div_nonneg hz0 hh_pos.le), ?_⟩, ?_, ?_⟩
        · rw [Int.floor_lt, Int.cast_natCast]; exact (div_lt_iff₀ hh_pos).mpr hz_lt
        · have := mul_le_mul_of_nonneg_right (Int.floor_le (z / h)) hh_pos.le
          rwa [div_mul_cancel₀ z hh_pos.ne'] at this
        · rw [Int.cast_add, Int.cast_one]
          have := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (z / h)).le hh_pos.le
          rwa [div_mul_cancel₀ z hh_pos.ne'] at this

/-- One-dimensional primal cell covering of $[0, D]$ when $N_x \ge 1$, $\Delta x \ge 0$, and
$N_x\,\Delta x = D$. -/
theorem biUnion_Icc_contagionNodeX {Nx : ℕ} {dx D : ℝ} (hNx : 1 ≤ Nx) (hdx : 0 ≤ dx)
    (hD : (Nx : ℝ) * dx = D) :
    (⋃ p ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
        Set.Icc (contagionNodeX dx p) (contagionNodeX dx (p + 1))) = Set.Icc 0 D :=
  biUnion_Icc_nodes_eq_Icc hNx hdx hD

/-- One-dimensional primal cell covering of $[0, 1]$ when $N_q \ge 1$ and $N_q\,\Delta q = 1$. -/
theorem biUnion_Icc_contagionNodeQ {Nq : ℕ} {dq : ℝ} (hNq : 1 ≤ Nq) (hQ : (Nq : ℝ) * dq = 1) :
    (⋃ l ∈ Finset.Ico (0 : ℤ) (Nq : ℤ),
        Set.Icc (contagionNodeQ dq l) (contagionNodeQ dq (l + 1))) = Set.Icc 0 1 := by
  have hNq_pos : (0 : ℝ) < (Nq : ℝ) := Nat.cast_pos.mpr (by omega)
  exact biUnion_Icc_nodes_eq_Icc hNq (nonneg_of_mul_nonneg_right (by linarith) hNq_pos) hQ

/-- Exact two-dimensional cell covering of $[0, D] \times [0, 1]$ by primal rectangular cells
$[x_p, x_{p + 1}] \times [q_l, q_{l + 1}]$ when $N_x\,\Delta x = D$ and $N_q\,\Delta q = 1$. -/
theorem biUnion_cells_contagionNode_eq_Icc_prod {Nx Nq : ℕ} {dx dq D : ℝ} (hNx : 1 ≤ Nx)
    (hNq : 1 ≤ Nq) (hdx : 0 ≤ dx) (hD : (Nx : ℝ) * dx = D) (hQ : (Nq : ℝ) * dq = 1) :
    (⋃ p ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ⋃ l ∈ Finset.Ico (0 : ℤ) (Nq : ℤ),
        Set.Icc (contagionNodeX dx p) (contagionNodeX dx (p + 1)) ×ˢ
          Set.Icc (contagionNodeQ dq l) (contagionNodeQ dq (l + 1))) =
      Set.Icc 0 D ×ˢ Set.Icc 0 1 := by
  conv_rhs => rw [← biUnion_Icc_contagionNodeX hNx hdx hD, ← biUnion_Icc_contagionNodeQ hNq hQ]
  ext ⟨x, q⟩
  simp only [Set.mem_prod, Set.mem_iUnion, exists_prop]
  tauto

private lemma biUnion_dual_Icc_eq_Icc {N : ℕ} {h L : ℝ} (hh : 0 < h) (hL : (N : ℝ) * h = L) :
    (⋃ k ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        Set.Icc ((((k - 1 : ℤ) : ℝ) + 1 / 2) * h) (((k : ℝ) + 1 / 2) * h) ∩ Set.Icc 0 L) =
      Set.Icc 0 L := by
  ext z
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_inter_iff, Set.mem_Icc]
  refine ⟨fun ⟨_, _, _, hz⟩ ↦ hz, fun ⟨hz0, hzL⟩ ↦ ?_⟩
  set k : ℤ := NumericalAnalysis.FiniteVolume.cellIndex h z with hk_def
  have hk_cell := NumericalAnalysis.FiniteVolume.isCellIndex_cellIndex hh z
  rw [NumericalAnalysis.FiniteVolume.isCellIndex_iff,
    NumericalAnalysis.FiniteVolume.cellLeftEdge_def,
    NumericalAnalysis.FiniteVolume.cellRightEdge_def] at hk_cell
  have hk0 : 0 ≤ k := by
    rw [hk_def, NumericalAnalysis.FiniteVolume.cellIndex_def, Int.le_floor, Int.cast_zero]
    linarith [div_nonneg hz0 hh.le]
  have hkN : k ≤ (N : ℤ) := by
    have hz_div : z / h ≤ (N : ℝ) := (div_le_iff₀ hh).mpr (hzL.trans_eq hL.symm)
    have hfl : (k : ℝ) ≤ z / h + 1 / 2 := by
      rw [hk_def, NumericalAnalysis.FiniteVolume.cellIndex_def]; exact Int.floor_le _
    have hlt : (k : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hlt_int : k < (N : ℤ) + 1 := by exact_mod_cast hlt
    omega
  refine ⟨k, ⟨hk0, hkN⟩, ⟨?_, hk_cell.2.le⟩, ⟨hz0, hzL⟩⟩
  rw [Int.cast_sub, Int.cast_one]
  convert hk_cell.1 using 1; ring

/-- Exact two-dimensional dual-cell partition of $[0, D] \times [0, 1]$ by staggered cells
$\bigl([x_{p - 1/2}, x_{p + 1/2}] \cap [0, D]\bigr) \times
\bigl([q_{l - 1/2}, q_{l + 1/2}] \cap [0, 1]\bigr)$ when $N_x\,\Delta x = D$ and
$N_q\,\Delta q = 1$. Including $l = 0$ and clipping to $[0, 1]$ repairs the Section 3.1
$l \in \{1, \dots, N_q\}$ indexing boundary shift (`README.md#formalization-notes`). -/
theorem biUnion_dualCells_contagionHalf_eq_Icc_prod {Nx Nq : ℕ} {dx dq D : ℝ} (hNq : 1 ≤ Nq)
    (hdx : 0 < dx) (hD : (Nx : ℝ) * dx = D) (hQ : (Nq : ℝ) * dq = 1) :
    (⋃ p ∈ Finset.Icc (0 : ℤ) (Nx : ℤ), ⋃ l ∈ Finset.Icc (0 : ℤ) (Nq : ℤ),
        (Set.Icc (contagionHalfX dx (p - 1)) (contagionHalfX dx p) ∩ Set.Icc 0 D) ×ˢ
          (Set.Icc (contagionHalfQ dq (l - 1)) (contagionHalfQ dq l) ∩ Set.Icc 0 1)) =
      Set.Icc 0 D ×ˢ Set.Icc 0 1 := by
  have hNq_pos : (0 : ℝ) < (Nq : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdq : 0 < dq := pos_of_mul_pos_right (by linarith) hNq_pos.le
  conv_rhs => rw [← biUnion_dual_Icc_eq_Icc hdx hD, ← biUnion_dual_Icc_eq_Icc hdq hQ]
  ext ⟨x, q⟩
  simp only [contagionHalfX_def, contagionHalfQ_def, Set.mem_prod, Set.mem_iUnion, exists_prop]
  tauto

/-- Counterexample to the literal Section 3.1 indexing (`crowd_dynamics_v2.tex` lines 1047–1050)
claiming that $[q_{l - 1/2}, q_{l + 1/2}]$ for $l \in \{1, \dots, N_q\}$ with $q_l = l\,\Delta q$
partitions $[0, 1]$: for every $N_q \ge 1$ and $\Delta q$ with $N_q\,\Delta q = 1$, $0$ is
omitted from the union, $1 + \Delta q / 2 > 1$ lies in the union, and the union is strictly
different from $[0, 1]$. -/
theorem not_mem_biUnion_contagionHalfQ_one_to_Nq {Nq : ℕ} {dq : ℝ} (hNq : 1 ≤ Nq)
    (hQ : (Nq : ℝ) * dq = 1) :
    (0 : ℝ) ∉ (⋃ l ∈ Finset.Icc (1 : ℤ) (Nq : ℤ),
        Set.Icc (contagionHalfQ dq (l - 1)) (contagionHalfQ dq l)) ∧
      (1 + dq / 2 : ℝ) ∈ (⋃ l ∈ Finset.Icc (1 : ℤ) (Nq : ℤ),
        Set.Icc (contagionHalfQ dq (l - 1)) (contagionHalfQ dq l)) ∧
      (⋃ l ∈ Finset.Icc (1 : ℤ) (Nq : ℤ),
        Set.Icc (contagionHalfQ dq (l - 1)) (contagionHalfQ dq l)) ≠ Set.Icc (0 : ℝ) 1 := by
  have hNq_pos : (0 : ℝ) < (Nq : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdq : 0 < dq := pos_of_mul_pos_right (by linarith) hNq_pos.le
  have hzero : (0 : ℝ) ∉ (⋃ l ∈ Finset.Icc (1 : ℤ) (Nq : ℤ),
      Set.Icc (contagionHalfQ dq (l - 1)) (contagionHalfQ dq l)) := by
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_Icc, contagionHalfQ_def, not_exists, not_and]
    intro l ⟨hl1, _⟩ hle _
    have hl1' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
    rw [Int.cast_sub, Int.cast_one] at hle
    nlinarith
  refine ⟨hzero, ?_, fun heq ↦ hzero (heq.symm ▸ Set.left_mem_Icc.mpr zero_le_one)⟩
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_Icc, contagionHalfQ_def, exists_prop]
  refine ⟨(Nq : ℤ), ⟨Int.ofNat_le.mpr hNq, le_rfl⟩, ?_, ?_⟩
  · push_cast
    nlinarith
  · push_cast
    linarith

/-- Pairwise disjointness of the half-open staggered 2D cells
$[x_{p - 1/2}, x_{p + 1/2}) \times [q_{l - 1/2}, q_{l + 1/2})$ for $\Delta x > 0$ and
$\Delta q > 0$. -/
theorem pairwiseDisjoint_Ico_contagionHalf {dx dq : ℝ} (hdx : 0 < dx) (hdq : 0 < dq) :
    Set.PairwiseDisjoint (Set.univ : Set (ℤ × ℤ)) (fun pl ↦
      Set.Ico (contagionHalfX dx (pl.1 - 1)) (contagionHalfX dx pl.1) ×ˢ
        Set.Ico (contagionHalfQ dq (pl.2 - 1)) (contagionHalfQ dq pl.2)) := by
  rintro ⟨p₁, l₁⟩ - ⟨p₂, l₂⟩ - hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro ⟨x, q⟩ ⟨hx₁, hq₁⟩ ⟨hx₂, hq₂⟩
  apply hne
  rw [contagionHalfX_pred_eq_cellLeftEdge, contagionHalfX_eq_cellRightEdge] at hx₁ hx₂
  rw [contagionHalfQ_pred_eq_cellLeftEdge, contagionHalfQ_eq_cellRightEdge] at hq₁ hq₂
  exact Prod.ext
    ((NumericalAnalysis.FiniteVolume.eq_cellIndex_of_isCellIndex hdx hx₁).trans
      (NumericalAnalysis.FiniteVolume.eq_cellIndex_of_isCellIndex hdx hx₂).symm)
    ((NumericalAnalysis.FiniteVolume.eq_cellIndex_of_isCellIndex hdq hq₁).trans
      (NumericalAnalysis.FiniteVolume.eq_cellIndex_of_isCellIndex hdq hq₂).symm)

/-- Coupled Courant-Friedrichs-Lewy (CFL) condition for the 2D $(x, q)$ contagion discretization:
positivity of scales and $\Delta t \le \min(\Delta x / v_{\max}, \Delta q / (2\gamma q_{\max}))$. -/
def SatisfiesContagionCFL (dt dx dq vmax gamma qmax : ℝ) : Prop :=
  0 < dt ∧ 0 < dx ∧ 0 < dq ∧ 0 < vmax ∧ 0 < gamma ∧ 0 < qmax ∧
    dt ≤ min (dx / vmax) (dq / (2 * gamma * qmax))

@[simp, grind =]
theorem satisfiesContagionCFL_iff (dt dx dq vmax gamma qmax : ℝ) :
    SatisfiesContagionCFL dt dx dq vmax gamma qmax ↔
      0 < dt ∧ 0 < dx ∧ 0 < dq ∧ 0 < vmax ∧ 0 < gamma ∧ 0 < qmax ∧
        dt ≤ min (dx / vmax) (dq / (2 * gamma * qmax)) := Iff.rfl

/-- Maximal admissible CFL time step
$\Delta t_{\mathrm{CFL}} = \min(\Delta x / v_{\max}, \Delta q / (2\,\gamma\,q_{\max}))$. -/
noncomputable def contagionCFLStep (dx dq vmax gamma qmax : ℝ) : ℝ :=
  min (dx / vmax) (dq / (2 * gamma * qmax))

theorem contagionCFLStep_def (dx dq vmax gamma qmax : ℝ) :
    contagionCFLStep dx dq vmax gamma qmax = min (dx / vmax) (dq / (2 * gamma * qmax)) := rfl

/-- Strict positivity of `contagionCFLStep` when all mesh and physical scales are positive. -/
theorem contagionCFLStep_pos {dx dq vmax gamma qmax : ℝ} (hdx : 0 < dx) (hdq : 0 < dq)
    (hv : 0 < vmax) (hgamma : 0 < gamma) (hq : 0 < qmax) :
    0 < contagionCFLStep dx dq vmax gamma qmax := by
  rw [contagionCFLStep_def, lt_min_iff]; exact ⟨div_pos hdx hv, div_pos hdq (by positivity)⟩

/-- `contagionCFLStep` satisfies `SatisfiesContagionCFL` whenever all scales are positive. -/
theorem satisfiesContagionCFL_contagionCFLStep {dx dq vmax gamma qmax : ℝ} (hdx : 0 < dx)
    (hdq : 0 < dq) (hv : 0 < vmax) (hgamma : 0 < gamma) (hq : 0 < qmax) :
    SatisfiesContagionCFL (contagionCFLStep dx dq vmax gamma qmax) dx dq vmax gamma qmax :=
  ⟨contagionCFLStep_pos hdx hdq hv hgamma hq, hdx, hdq, hv, hgamma, hq, le_rfl⟩

namespace SatisfiesContagionCFL

variable {dt dx dq vmax gamma qmax : ℝ}

/-- Strict positivity of $\Delta t$. -/
theorem dt_pos (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) : 0 < dt := h.1
/-- Strict positivity of $\Delta x$. -/
theorem dx_pos (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) : 0 < dx := h.2.1
/-- Strict positivity of $\Delta q$. -/
theorem dq_pos (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) : 0 < dq := h.2.2.1
/-- Strict positivity of $v_{\max}$. -/
theorem vmax_pos (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) : 0 < vmax := h.2.2.2.1
/-- Strict positivity of $\gamma$. -/
theorem gamma_pos (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) : 0 < gamma := h.2.2.2.2.1
/-- Strict positivity of $q_{\max}$. -/
theorem qmax_pos (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) : 0 < qmax := h.2.2.2.2.2.1

/-- Upper bound $\Delta t \le \mathrm{contagionCFLStep}$. -/
theorem dt_le_contagionCFLStep (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) :
    dt ≤ contagionCFLStep dx dq vmax gamma qmax := h.2.2.2.2.2.2

/-- Spatial CFL bound $\Delta t \le \Delta x / v_{\max}$. -/
theorem dt_le_dx_div_vmax (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) :
    dt ≤ dx / vmax := h.dt_le_contagionCFLStep.trans (min_le_left _ _)

/-- Exposure CFL bound $\Delta t \le \Delta q / (2\,\gamma\,q_{\max})$. -/
theorem dt_le_dq_div_two_gamma_qmax (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) :
    dt ≤ dq / (2 * gamma * qmax) := h.dt_le_contagionCFLStep.trans (min_le_right _ _)

/-- Spatial Courant bound $(\Delta t / \Delta x)\,v_{\max} \le 1$. -/
theorem div_dx_mul_vmax_le_one (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) :
    (dt / dx) * vmax ≤ 1 := by
  rw [div_mul_eq_mul_div, div_le_one h.dx_pos]
  exact (le_div_iff₀ h.vmax_pos).mp h.dt_le_dx_div_vmax

/-- Exposure Courant bound $\gamma\,(\Delta t / \Delta q)\,q_{\max} \le 1 / 2$. -/
theorem gamma_mul_div_dq_mul_qmax_le_half (h : SatisfiesContagionCFL dt dx dq vmax gamma qmax) :
    gamma * (dt / dq) * qmax ≤ 1 / 2 := by
  have hpos : 0 < 2 * gamma * qmax := mul_pos (mul_pos zero_lt_two h.gamma_pos) h.qmax_pos
  have h1 : dt * (2 * gamma * qmax) ≤ dq := (le_div_iff₀ hpos).mp h.dt_le_dq_div_two_gamma_qmax
  have h2 : (dt * (2 * gamma * qmax)) / dq ≤ 1 := (div_le_one h.dq_pos).mpr h1
  have heq : gamma * (dt / dq) * qmax = ((dt * (2 * gamma * qmax)) / dq) / 2 := by ring
  linarith

end SatisfiesContagionCFL

end UniformMesh

/-! ### 2. Semi-Discrete Upwind and Forward-Euler Schemes -/

section UpwindAndEuler

/-- Spatial upwind numerical flux $\eta_{j, l} = v_j \cos\theta_j\,h_{j, l}$ at cell $(j, l)$. -/
noncomputable def contagionFluxX (v θ : ℤ → ℝ) (h : ℤ → ℤ → ℝ) (j l : ℤ) : ℝ :=
  v j * Real.cos (θ j) * h j l

/-- Exposure upwind numerical flux $\xi_{j, l + 1/2} = \max(q^*_j - q_{l + 1/2}, 0)\,h_{j, l}$. -/
noncomputable def contagionFluxQ (qStar : ℤ → ℝ) (dq : ℝ) (h : ℤ → ℤ → ℝ) (j l : ℤ) : ℝ :=
  max (qStar j - contagionHalfQ dq l) 0 * h j l

/-- Semi-discrete first-order upwind operator
$-\bigl((\eta_{j, l} - \eta_{j - 1, l})/\Delta x +
\gamma\,(\xi_{j, l + 1/2} - \xi_{j, l - 1/2})/\Delta q\bigr)$. -/
noncomputable def contagionSemiDiscreteRHS (dx dq gamma : ℝ) (v θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) (j l : ℤ) : ℝ :=
  -((contagionFluxX v θ h j l - contagionFluxX v θ h (j - 1) l) / dx +
    gamma * ((contagionFluxQ qStar dq h j l - contagionFluxQ qStar dq h j (l - 1)) / dq))

/-- Semi-discrete first-order upwind ODE solution predicate on $[a, b]$. -/
def IsSemiDiscreteUpwindSolution (dx dq gamma : ℝ) (v θ : ℤ → ℝ) (qStar : ℝ → ℤ → ℝ)
    (h : ℝ → ℤ → ℤ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ j l : ℤ,
    HasDerivWithinAt (fun s ↦ h s j l)
      (contagionSemiDiscreteRHS dx dq gamma v θ (qStar t) (h t) j l) (Set.Icc a b) t

/-- Forward-Euler time update $h_{j, l}^{m + 1} = h_{j, l}^m + \Delta t\,\mathrm{RHS}$. -/
noncomputable def contagionEulerStep (dt dx dq gamma : ℝ) (v θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) (j l : ℤ) : ℝ :=
  h j l + dt * contagionSemiDiscreteRHS dx dq gamma v θ qStar h j l

theorem contagionFluxX_def (v θ : ℤ → ℝ) (h : ℤ → ℤ → ℝ) (j l : ℤ) :
    contagionFluxX v θ h j l = v j * Real.cos (θ j) * h j l := rfl

theorem contagionFluxQ_def (qStar : ℤ → ℝ) (dq : ℝ) (h : ℤ → ℤ → ℝ) (j l : ℤ) :
    contagionFluxQ qStar dq h j l = max (qStar j - contagionHalfQ dq l) 0 * h j l := rfl

theorem contagionSemiDiscreteRHS_def (dx dq gamma : ℝ) (v θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) (j l : ℤ) :
    contagionSemiDiscreteRHS dx dq gamma v θ qStar h j l =
      -((contagionFluxX v θ h j l - contagionFluxX v θ h (j - 1) l) / dx +
        gamma * ((contagionFluxQ qStar dq h j l - contagionFluxQ qStar dq h j (l - 1)) / dq)) :=
  rfl

@[simp, grind =]
theorem isSemiDiscreteUpwindSolution_iff (dx dq gamma : ℝ) (v θ : ℤ → ℝ)
    (qStar : ℝ → ℤ → ℝ) (h : ℝ → ℤ → ℤ → ℝ) (a b : ℝ) :
    IsSemiDiscreteUpwindSolution dx dq gamma v θ qStar h a b ↔
      ∀ t ∈ Set.Icc a b, ∀ j l : ℤ,
        HasDerivWithinAt (fun s ↦ h s j l)
          (contagionSemiDiscreteRHS dx dq gamma v θ (qStar t) (h t) j l) (Set.Icc a b) t :=
  Iff.rfl

theorem contagionEulerStep_def (dt dx dq gamma : ℝ) (v θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) (j l : ℤ) :
    contagionEulerStep dt dx dq gamma v θ qStar h j l =
      h j l + dt * contagionSemiDiscreteRHS dx dq gamma v θ qStar h j l := rfl

@[simp, grind =]
theorem contagionFluxX_zero_vel (θ : ℤ → ℝ) (h : ℤ → ℤ → ℝ) (j l : ℤ) :
    contagionFluxX (fun _ ↦ 0) θ h j l = 0 := by simp [contagionFluxX]

@[simp, grind =]
theorem contagionFluxX_zero_h (v θ : ℤ → ℝ) (j l : ℤ) :
    contagionFluxX v θ (fun _ _ ↦ 0) j l = 0 := by simp [contagionFluxX]

@[simp, grind =]
theorem contagionFluxQ_zero_h (qStar : ℤ → ℝ) (dq : ℝ) (j l : ℤ) :
    contagionFluxQ qStar dq (fun _ _ ↦ 0) j l = 0 := by simp [contagionFluxQ]

/-- Vanishing of $\xi_{j, l + 1/2}$ whenever $q^*_j \le q_{l + 1/2}$. -/
theorem contagionFluxQ_eq_zero_of_le {qStar : ℤ → ℝ} {dq : ℝ} (h : ℤ → ℤ → ℝ) {j l : ℤ}
    (hq : qStar j ≤ contagionHalfQ dq l) :
    contagionFluxQ qStar dq h j l = 0 := by
  rw [contagionFluxQ_def, max_eq_right (sub_nonpos.mpr hq), zero_mul]

/-- Nonnegativity of `contagionFluxQ` whenever $h_{j, l} \ge 0$. -/
theorem contagionFluxQ_nonneg (qStar : ℤ → ℝ) (dq : ℝ) {h : ℤ → ℤ → ℝ} {j l : ℤ}
    (hh : 0 ≤ h j l) : 0 ≤ contagionFluxQ qStar dq h j l :=
  mul_nonneg (le_max_right _ 0) hh

@[simp, grind =]
theorem contagionEulerStep_zero_dt (dx dq gamma : ℝ) (v θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) (j l : ℤ) :
    contagionEulerStep 0 dx dq gamma v θ qStar h j l = h j l := by simp [contagionEulerStep]

/-- Forward-Euler formula in exact flux-difference subtraction form. -/
theorem contagionEulerStep_eq_sub (dt dx dq gamma : ℝ) (v θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) (j l : ℤ) :
    contagionEulerStep dt dx dq gamma v θ qStar h j l =
      h j l - dt * ((contagionFluxX v θ h j l - contagionFluxX v θ h (j - 1) l) / dx +
        gamma * ((contagionFluxQ qStar dq h j l - contagionFluxQ qStar dq h j (l - 1)) / dq)) := by
  rw [contagionEulerStep_def, contagionSemiDiscreteRHS_def]; ring

/-- Explicit three-point upwind stencil expansion of `contagionEulerStep`. -/
theorem contagionEulerStep_eq_stencil (dt dx dq gamma : ℝ) (v θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) (j l : ℤ) :
    contagionEulerStep dt dx dq gamma v θ qStar h j l =
      (1 - (dt / dx) * (v j * Real.cos (θ j)) -
          gamma * (dt / dq) * max (qStar j - contagionHalfQ dq l) 0) * h j l +
        (dt / dx) * (v (j - 1) * Real.cos (θ (j - 1))) * h (j - 1) l +
        gamma * (dt / dq) * max (qStar j - contagionHalfQ dq (l - 1)) 0 * h j (l - 1) := by
  rw [contagionEulerStep_eq_sub, contagionFluxX_def, contagionFluxX_def,
    contagionFluxQ_def, contagionFluxQ_def]
  simp only [div_eq_mul_inv]; ring

/-! #### Exact Discrete Conservation Laws -/

/-- Telescoping sum of exposure flux differences $\xi_{j, l + 1/2} - \xi_{j, l - 1/2}$ over
$[l_{\min}, l_{\max}]$. -/
theorem sum_contagionFluxQ_sub_telescoping (qStar : ℤ → ℝ) (dq : ℝ) (h : ℤ → ℤ → ℝ)
    (j : ℤ) {lMin lMax : ℤ} (hl : lMin ≤ lMax) :
    ∑ l ∈ Finset.Icc lMin lMax,
        (contagionFluxQ qStar dq h j l - contagionFluxQ qStar dq h j (l - 1)) =
      contagionFluxQ qStar dq h j lMax - contagionFluxQ qStar dq h j (lMin - 1) :=
  NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int (contagionFluxQ qStar dq h j) hl

/-- Vanishing of total exposure flux difference at spatial node $j$ when
$q^*_j \le q_{l_{\max} + 1/2}$ and $h_{j, l_{\min} - 1} = 0$. -/
theorem sum_contagionFluxQ_sub_eq_zero (qStar : ℤ → ℝ) (dq : ℝ) (h : ℤ → ℤ → ℝ)
    {j lMin lMax : ℤ} (hl : lMin ≤ lMax) (hqTop : qStar j ≤ contagionHalfQ dq lMax)
    (hhBot : h j (lMin - 1) = 0) :
    ∑ l ∈ Finset.Icc lMin lMax,
        (contagionFluxQ qStar dq h j l - contagionFluxQ qStar dq h j (l - 1)) = 0 := by
  rw [sum_contagionFluxQ_sub_telescoping qStar dq h j hl,
    contagionFluxQ_eq_zero_of_le h hqTop, contagionFluxQ_def, hhBot, mul_zero, sub_self]

/-- Summing `contagionSemiDiscreteRHS` over $l \in [l_{\min}, l_{\max}]$ cancels the exposure
fluxes when $q^*_j \le q_{l_{\max} + 1/2}$ and $h_{j, l_{\min} - 1} = 0$. -/
theorem sum_contagionSemiDiscreteRHS_q (dx dq gamma : ℝ) (v θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) {j lMin lMax : ℤ} (hl : lMin ≤ lMax)
    (hqTop : qStar j ≤ contagionHalfQ dq lMax) (hhBot : h j (lMin - 1) = 0) :
    ∑ l ∈ Finset.Icc lMin lMax,
        contagionSemiDiscreteRHS dx dq gamma v θ qStar h j l =
      -((∑ l ∈ Finset.Icc lMin lMax, contagionFluxX v θ h j l) -
          ∑ l ∈ Finset.Icc lMin lMax, contagionFluxX v θ h (j - 1) l) / dx := by
  simp_rw [contagionSemiDiscreteRHS_def, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div]
  rw [sum_contagionFluxQ_sub_eq_zero qStar dq h hl hqTop hhBot, zero_div, mul_zero, add_zero,
    Finset.sum_sub_distrib, neg_div]

/-- Exact 2D discrete conservation identity for `contagionEulerStep` over
$[j_{\min}, j_{\max}] \times [l_{\min}, l_{\max}]$. -/
theorem sum_contagionEulerStep_Icc (dt dx dq gamma : ℝ) (v θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) {jMin jMax lMin lMax : ℤ} (hj : jMin ≤ jMax) (hl : lMin ≤ lMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax,
        contagionEulerStep dt dx dq gamma v θ qStar h j l =
      (∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax, h j l) -
        (dt / dx) *
          ((∑ l ∈ Finset.Icc lMin lMax, contagionFluxX v θ h jMax l) -
            ∑ l ∈ Finset.Icc lMin lMax, contagionFluxX v θ h (jMin - 1) l) -
        gamma * (dt / dq) *
          ((∑ j ∈ Finset.Icc jMin jMax, contagionFluxQ qStar dq h j lMax) -
            ∑ j ∈ Finset.Icc jMin jMax, contagionFluxQ qStar dq h j (lMin - 1)) := by
  have hrew : ∀ j l : ℤ,
      contagionEulerStep dt dx dq gamma v θ qStar h j l =
        h j l - (dt / dx) * (contagionFluxX v θ h j l - contagionFluxX v θ h (j - 1) l) -
          gamma * (dt / dq) *
            (contagionFluxQ qStar dq h j l - contagionFluxQ qStar dq h j (l - 1)) :=
    fun j l ↦ by rw [contagionEulerStep_eq_sub]; simp only [div_eq_mul_inv]; ring
  simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 2
  · congr 1
    rw [Finset.sum_comm]
    simp_rw [NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int (fun j ↦ contagionFluxX v θ h j _)
      hj]
    rw [Finset.sum_sub_distrib]
  · simp_rw [sum_contagionFluxQ_sub_telescoping qStar dq h _ hl]
    rw [Finset.sum_sub_distrib]

/-- Corridor outflow mass non-increase: under zero inflow at $j_{\min} - 1$, nonnegative exit
advection $v_{j_{\max}}\cos\theta_{j_{\max}} \ge 0$, nonnegative exit density,
$h_{j, l_{\min} - 1} = 0$, and $q^*_j \le q_{l_{\max} + 1/2}$, total discrete mass is
non-increasing over one forward-Euler step. -/
theorem sum_contagionEulerStep_Icc_le {dt dx dq gamma : ℝ} {v θ qStar : ℤ → ℝ}
    {h : ℤ → ℤ → ℝ} {jMin jMax lMin lMax : ℤ} (hdt : 0 ≤ dt) (hdx : 0 < dx)
    (hj : jMin ≤ jMax) (hl : lMin ≤ lMax)
    (hInflow : ∀ l ∈ Finset.Icc lMin lMax, h (jMin - 1) l = 0)
    (hOutVel : 0 ≤ v jMax * Real.cos (θ jMax))
    (hOutDens : ∀ l ∈ Finset.Icc lMin lMax, 0 ≤ h jMax l)
    (hhBot : ∀ j ∈ Finset.Icc jMin jMax, h j (lMin - 1) = 0)
    (hqTop : ∀ j ∈ Finset.Icc jMin jMax, qStar j ≤ contagionHalfQ dq lMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax,
        contagionEulerStep dt dx dq gamma v θ qStar h j l ≤
      ∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax, h j l := by
  rw [sum_contagionEulerStep_Icc dt dx dq gamma v θ qStar h hj hl]
  have hIn : ∑ l ∈ Finset.Icc lMin lMax, contagionFluxX v θ h (jMin - 1) l = 0 :=
    Finset.sum_eq_zero fun l hl_m ↦ by simp [contagionFluxX, hInflow l hl_m]
  have hQTop : ∑ j ∈ Finset.Icc jMin jMax, contagionFluxQ qStar dq h j lMax = 0 :=
    Finset.sum_eq_zero fun j hj_m ↦ contagionFluxQ_eq_zero_of_le h (hqTop j hj_m)
  have hQBot : ∑ j ∈ Finset.Icc jMin jMax, contagionFluxQ qStar dq h j (lMin - 1) = 0 :=
    Finset.sum_eq_zero fun j hj_m ↦ by simp [contagionFluxQ, hhBot j hj_m]
  have hOut : 0 ≤ ∑ l ∈ Finset.Icc lMin lMax, contagionFluxX v θ h jMax l :=
    Finset.sum_nonneg fun l hl_m ↦ mul_nonneg hOutVel (hOutDens l hl_m)
  rw [hIn, sub_zero, hQTop, hQBot, sub_zero, mul_zero, sub_zero]
  linarith [mul_nonneg (div_nonneg hdt hdx.le) hOut]

/-- Strict discrete mass conservation under matching (periodic) spatial boundary fluxes and closed
exposure boundaries. -/
theorem sum_contagionEulerStep_Icc_eq_of_periodic_x (dt dx dq gamma : ℝ) (v θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) {jMin jMax lMin lMax : ℤ} (hj : jMin ≤ jMax) (hl : lMin ≤ lMax)
    (hPer : ∀ l ∈ Finset.Icc lMin lMax,
      contagionFluxX v θ h jMax l = contagionFluxX v θ h (jMin - 1) l)
    (hhBot : ∀ j ∈ Finset.Icc jMin jMax, h j (lMin - 1) = 0)
    (hqTop : ∀ j ∈ Finset.Icc jMin jMax, qStar j ≤ contagionHalfQ dq lMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax,
        contagionEulerStep dt dx dq gamma v θ qStar h j l =
      ∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax, h j l := by
  have hQTop : ∑ j ∈ Finset.Icc jMin jMax, contagionFluxQ qStar dq h j lMax = 0 :=
    Finset.sum_eq_zero fun j hj_m ↦ contagionFluxQ_eq_zero_of_le h (hqTop j hj_m)
  have hQBot : ∑ j ∈ Finset.Icc jMin jMax, contagionFluxQ qStar dq h j (lMin - 1) = 0 :=
    Finset.sum_eq_zero fun j hj_m ↦ by simp [contagionFluxQ, hhBot j hj_m]
  rw [sum_contagionEulerStep_Icc dt dx dq gamma v θ qStar h hj hl,
    Finset.sum_congr rfl hPer, sub_self, mul_zero, sub_zero, hQTop, hQBot,
    sub_self, mul_zero, sub_zero]

/-- Strict discrete mass conservation for stationary crowds ($v = 0$) when
$h_{j, l_{\min} - 1} = 0$ and $q^*_j \le q_{l_{\max} + 1/2}$. -/
theorem sum_contagionEulerStep_Icc_eq_of_zero_vel (dt dx dq gamma : ℝ) (θ qStar : ℤ → ℝ)
    (h : ℤ → ℤ → ℝ) {jMin jMax lMin lMax : ℤ} (hj : jMin ≤ jMax) (hl : lMin ≤ lMax)
    (hhBot : ∀ j ∈ Finset.Icc jMin jMax, h j (lMin - 1) = 0)
    (hqTop : ∀ j ∈ Finset.Icc jMin jMax, qStar j ≤ contagionHalfQ dq lMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax,
        contagionEulerStep dt dx dq gamma (fun _ ↦ 0) θ qStar h j l =
      ∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax, h j l :=
  sum_contagionEulerStep_Icc_eq_of_periodic_x dt dx dq gamma (fun _ ↦ 0) θ qStar h hj hl
    (fun _ _ ↦ by simp) hhBot hqTop

/-- Continuous-time total discrete mass conservation on $[a, b]$ for any solution of
`IsSemiDiscreteUpwindSolution` under matching spatial boundary fluxes and closed exposure
boundaries. -/
theorem IsSemiDiscreteUpwindSolution.sum_Icc_eq_of_periodic_x {dx dq gamma : ℝ}
    {v θ : ℤ → ℝ} {qStar : ℝ → ℤ → ℝ} {h : ℝ → ℤ → ℤ → ℝ} {a b : ℝ}
    (hsol : IsSemiDiscreteUpwindSolution dx dq gamma v θ qStar h a b)
    {jMin jMax lMin lMax : ℤ} (hj : jMin ≤ jMax) (hl : lMin ≤ lMax)
    (hPer : ∀ t ∈ Set.Icc a b, ∀ l ∈ Finset.Icc lMin lMax,
      contagionFluxX v θ (h t) jMax l = contagionFluxX v θ (h t) (jMin - 1) l)
    (hhBot : ∀ t ∈ Set.Icc a b, ∀ j ∈ Finset.Icc jMin jMax, h t j (lMin - 1) = 0)
    (hqTop : ∀ t ∈ Set.Icc a b, ∀ j ∈ Finset.Icc jMin jMax,
      qStar t j ≤ contagionHalfQ dq lMax)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    (∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax, h t₁ j l) =
      ∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax, h t₂ j l := by
  let M : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax, h s j l
  have hderiv0 : ∀ t ∈ Set.Icc a b, HasDerivWithinAt M (0 : ℝ) (Set.Icc a b) t := by
    intro t ht
    have hd : HasDerivWithinAt M
        (∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax,
          contagionSemiDiscreteRHS dx dq gamma v θ (qStar t) (h t) j l) (Set.Icc a b) t :=
      HasDerivWithinAt.fun_sum fun j _ ↦ HasDerivWithinAt.fun_sum fun l _ ↦ hsol t ht j l
    have hsum0 : (∑ j ∈ Finset.Icc jMin jMax, ∑ l ∈ Finset.Icc lMin lMax,
        contagionSemiDiscreteRHS dx dq gamma v θ (qStar t) (h t) j l) = 0 := by
      have hq : ∀ j ∈ Finset.Icc jMin jMax,
          ∑ l ∈ Finset.Icc lMin lMax,
              contagionSemiDiscreteRHS dx dq gamma v θ (qStar t) (h t) j l =
            -((∑ l ∈ Finset.Icc lMin lMax, contagionFluxX v θ (h t) j l) -
                ∑ l ∈ Finset.Icc lMin lMax, contagionFluxX v θ (h t) (j - 1) l) / dx :=
        fun j hj_m ↦ sum_contagionSemiDiscreteRHS_q dx dq gamma v θ (qStar t) (h t) hl
          (hqTop t ht j hj_m) (hhBot t ht j hj_m)
      rw [Finset.sum_congr rfl hq]
      simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
      rw [NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int
        (fun j ↦ ∑ l ∈ Finset.Icc lMin lMax, contagionFluxX v θ (h t) j l) hj,
        Finset.sum_congr rfl (hPer t ht), sub_self, zero_div, neg_zero]
    rwa [hsum0] at hd
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hderiv0
    (fun _ _ ↦ by simp) (convex_Icc a b) ht₂ ht₁
  rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hle
  exact hle

/-! #### Positivity and Monotonicity -/

/-- Monotonicity of `contagionEulerStep` in $h$ under nonnegative upwind advection and the
positive-weight stencil budget. -/
theorem contagionEulerStep_mono {dt dx dq gamma : ℝ} {v θ qStar : ℤ → ℝ}
    {h₁ h₂ : ℤ → ℤ → ℝ} {j l : ℤ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hdq : 0 < dq)
    (hgamma : 0 ≤ gamma) (hv : ∀ k, 0 ≤ v k * Real.cos (θ k))
    (hbudget : (dt / dx) * (v j * Real.cos (θ j)) +
      gamma * (dt / dq) * max (qStar j - contagionHalfQ dq l) 0 ≤ 1)
    (hh : ∀ k m, h₁ k m ≤ h₂ k m) :
    contagionEulerStep dt dx dq gamma v θ qStar h₁ j l ≤
      contagionEulerStep dt dx dq gamma v θ qStar h₂ j l := by
  rw [contagionEulerStep_eq_stencil, contagionEulerStep_eq_stencil]
  have hw0 : 0 ≤ 1 - (dt / dx) * (v j * Real.cos (θ j)) -
      gamma * (dt / dq) * max (qStar j - contagionHalfQ dq l) 0 := by linarith
  have hw1 : 0 ≤ (dt / dx) * (v (j - 1) * Real.cos (θ (j - 1))) :=
    mul_nonneg (div_nonneg hdt hdx.le) (hv (j - 1))
  have hw2 : 0 ≤ gamma * (dt / dq) * max (qStar j - contagionHalfQ dq (l - 1)) 0 :=
    mul_nonneg (mul_nonneg hgamma (div_nonneg hdt hdq.le)) (le_max_right _ 0)
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (hh j l) hw0)
      (mul_le_mul_of_nonneg_left (hh (j - 1) l) hw1))
    (mul_le_mul_of_nonneg_left (hh j (l - 1)) hw2)

/-- Nonnegativity preservation of `contagionEulerStep` under nonnegative upwind advection and the
positive-weight stencil budget. -/
theorem contagionEulerStep_nonneg {dt dx dq gamma : ℝ} {v θ qStar : ℤ → ℝ}
    {h : ℤ → ℤ → ℝ} {j l : ℤ} (hdt : 0 ≤ dt) (hdx : 0 < dx) (hdq : 0 < dq)
    (hgamma : 0 ≤ gamma) (hv : ∀ k, 0 ≤ v k * Real.cos (θ k))
    (hh : ∀ k m, 0 ≤ h k m)
    (hbudget : (dt / dx) * (v j * Real.cos (θ j)) +
      gamma * (dt / dq) * max (qStar j - contagionHalfQ dq l) 0 ≤ 1) :
    0 ≤ contagionEulerStep dt dx dq gamma v θ qStar h j l := by
  have h0 : contagionEulerStep dt dx dq gamma v θ qStar (fun _ _ ↦ 0) j l = 0 := by
    simp [contagionEulerStep, contagionSemiDiscreteRHS]
  rw [← h0]; exact contagionEulerStep_mono hdt hdx hdq hgamma hv hbudget hh

/-- Positivity of `contagionEulerStep` at $l \ge 0$ deduced from `SatisfiesContagionCFL` whenever
$\Delta t\,v_{\max} \le \Delta x / 2$, $v_j\cos\theta_j \le v_{\max}$, and $q^*_j \le q_{\max}$. -/
theorem SatisfiesContagionCFL.contagionEulerStep_nonneg {dt dx dq vmax gamma qmax : ℝ}
    {v θ qStar : ℤ → ℝ} {h : ℤ → ℤ → ℝ} {j l : ℤ}
    (hcfl : SatisfiesContagionCFL dt dx dq vmax gamma qmax) (hdtx : dt * vmax ≤ dx / 2)
    (hv_nonneg : ∀ k, 0 ≤ v k * Real.cos (θ k)) (hv_le : v j * Real.cos (θ j) ≤ vmax)
    (hq_le : qStar j ≤ qmax) (hl : 0 ≤ l) (hh : ∀ k m, 0 ≤ h k m) :
    0 ≤ contagionEulerStep dt dx dq gamma v θ qStar h j l := by
  apply Papers.arxiv_2103_15151.contagionEulerStep_nonneg hcfl.dt_pos.le hcfl.dx_pos hcfl.dq_pos
    hcfl.gamma_pos.le hv_nonneg hh
  have hx_half : (dt / dx) * (v j * Real.cos (θ j)) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hv_le (div_nonneg hcfl.dt_pos.le hcfl.dx_pos.le)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hcfl.dx_pos]; linarith
  have hq_max : max (qStar j - contagionHalfQ dq l) 0 ≤ qmax :=
    max_le (by linarith [contagionHalfQ_nonneg hcfl.dq_pos.le hl]) hcfl.qmax_pos.le
  have hq_half : gamma * (dt / dq) * max (qStar j - contagionHalfQ dq l) 0 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hq_max
      (mul_nonneg hcfl.gamma_pos.le (div_nonneg hcfl.dt_pos.le hcfl.dq_pos.le))).trans
      hcfl.gamma_mul_div_dq_mul_qmax_le_half
  linarith

/-- Unconditional positivity of `contagionEulerStep` for stationary crowds ($v = 0$) at $l \ge 0$
whenever $0 < \Delta t \le \Delta q / (2\,\gamma\,q_{\max})$ and $q^*_j \le q_{\max}$. -/
theorem contagionEulerStep_nonneg_zero_vel {dt dx dq gamma qmax : ℝ} {θ qStar : ℤ → ℝ}
    {h : ℤ → ℤ → ℝ} {j l : ℤ} (hdt : 0 < dt) (hdq : 0 < dq) (hgamma : 0 < gamma)
    (hqmax : 0 < qmax) (hdt_le : dt ≤ dq / (2 * gamma * qmax))
    (hq_le : qStar j ≤ qmax) (hl : 0 ≤ l) (hh : ∀ k m, 0 ≤ h k m) :
    0 ≤ contagionEulerStep dt dx dq gamma (fun _ ↦ 0) θ qStar h j l := by
  have heq : contagionEulerStep dt dx dq gamma (fun _ ↦ 0) θ qStar h j l =
      contagionEulerStep dt 1 dq gamma (fun _ ↦ 0) θ qStar h j l := by
    simp [contagionEulerStep, contagionSemiDiscreteRHS]
  rw [heq]
  have hcfl : SatisfiesContagionCFL dt 1 dq (1 / (2 * dt)) gamma qmax := by
    refine ⟨hdt, one_pos, hdq, by positivity, hgamma, hqmax, le_min ?_ hdt_le⟩
    rw [div_div_eq_mul_div, one_mul]; linarith
  refine hcfl.contagionEulerStep_nonneg ?_ (fun _ ↦ by simp)
    (by rw [zero_mul]; positivity) hq_le hl hh
  field_simp [hdt.ne']; linarith

/-! #### First-Order Consistency on Smooth $C^2$ Profiles -/

/-- One-dimensional backward-difference Taylor error bound: for $f \in C^2(\mathbb{R})$, $h > 0$,
and $|f''| \le M_2$ on $[x - h, x]$, $|(f(x) - f(x - h))/h - f'(x)| \le \frac{1}{2}\,M_2\,h$. -/
theorem abs_backwardDiff_sub_deriv_le {f : ℝ → ℝ} {x h M₂ : ℝ} (hf : ContDiff ℝ 2 f)
    (hh : 0 < h) (hM₂ : ∀ ξ ∈ Set.Icc (x - h) x, |deriv (deriv f) ξ| ≤ M₂) :
    |(f x - f (x - h)) / h - deriv f x| ≤ (1 / 2) * M₂ * h := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf1 : ContDiff ℝ 1 (deriv f) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hf; exact hf.2.2
  have hdf_int :=
    (hf1.continuous_deriv le_rfl).intervalIntegrable (μ := MeasureTheory.volume) (x - h) x
  have hftc : ∫ t in (x - h)..x, deriv f t = f x - f (x - h) :=
    intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hf1.differentiable one_ne_zero t) hdf_int
  have hconst : ∫ t in (x - h)..x, deriv f x = h * deriv f x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hdiff_int :
      (f x - f (x - h)) - h * deriv f x = ∫ t in (x - h)..x, (deriv f t - deriv f x) := by
    rw [← hftc, ← hconst, ← intervalIntegral.integral_sub hdf_int intervalIntegrable_const]
  have hlip : ∀ t ∈ Set.Ioc (x - h) x, ‖deriv f t - deriv f x‖ ≤ M₂ * (x - t) := by
    intro t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (x - h) x)
      (fun ξ _ ↦ hdf1.differentiable one_ne_zero ξ)
      (fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hM₂ ξ hξ)
      (convex_Icc (x - h) x) (Set.Ioc_subset_Icc_self ht) ⟨by linarith, le_rfl⟩
    have hxt : ‖x - t‖ = x - t := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
    rwa [norm_sub_rev (deriv f x) (deriv f t), hxt] at hmvt
  have hint_bound :
      ‖∫ t in (x - h)..x, (deriv f t - deriv f x)‖ ≤ ∫ t in (x - h)..x, M₂ * (x - t) :=
    intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun t ht ↦ hlip t ht)
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  have hrhs : ∫ t in (x - h)..x, M₂ * (x - t) = (1 / 2) * M₂ * h ^ 2 := by
    have hd : ∀ t ∈ Set.uIcc (x - h) x,
        HasDerivAt (fun s ↦ -((1 / 2) * M₂ * ((x - s) * (x - s)))) (M₂ * (x - t)) t :=
      fun t _ ↦ by
        have hlin : HasDerivAt (fun s ↦ x - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub x
        convert ((hlin.mul hlin).const_mul ((1 / 2) * M₂)).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)]; ring
  rw [hrhs, ← hdiff_int, Real.norm_eq_abs] at hint_bound
  have hdiv : |(f x - f (x - h)) / h - deriv f x| = |(f x - f (x - h)) - h * deriv f x| / h := by
    rw [show (f x - f (x - h)) / h - deriv f x = ((f x - f (x - h)) - h * deriv f x) / h by
      field_simp [hh.ne'], abs_div, abs_of_pos hh]
  rw [hdiv, div_le_iff₀ hh]; linarith

/-- Quantitative first-order spatial-exposure consistency of `contagionSemiDiscreteRHS` on any
$C^2$ profile $H : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ with constant velocity
$(v_0, \theta_0)$ in the active contagion regime $q_{l + 1/2} \le q^*_j$. -/
theorem abs_contagionSemiDiscreteRHS_sub_pde_le {H : ℝ × ℝ → ℝ}
    {dx dq gamma v₀ θ₀ Mxx Mq Mqq : ℝ} {qStar : ℤ → ℝ} {j l : ℤ}
    (hH : ContDiff ℝ 2 H) (hdx : 0 < dx) (hdq : 0 < dq) (hgamma : 0 ≤ gamma)
    (hqActive : contagionHalfQ dq l ≤ qStar j)
    (hMxx : ∀ ξ ∈ Set.Icc (contagionNodeX dx (j - 1)) (contagionNodeX dx j),
      |deriv (deriv (fun x ↦ H (x, contagionNodeQ dq l))) ξ| ≤ Mxx)
    (hMq : ∀ ζ ∈ Set.Icc (contagionNodeQ dq (l - 1)) (contagionNodeQ dq l),
      |deriv (fun q ↦ H (contagionNodeX dx j, q)) ζ| ≤ Mq)
    (hMqq : ∀ ζ ∈ Set.Icc (contagionNodeQ dq (l - 1)) (contagionNodeQ dq l),
      |deriv (deriv (fun q ↦ H (contagionNodeX dx j, q))) ζ| ≤ Mqq) :
    |contagionSemiDiscreteRHS dx dq gamma (fun _ ↦ v₀) (fun _ ↦ θ₀) qStar
        (fun k m ↦ H (contagionNodeX dx k, contagionNodeQ dq m)) j l -
      (-(v₀ * Real.cos θ₀ * deriv (fun x ↦ H (x, contagionNodeQ dq l)) (contagionNodeX dx j) +
        gamma * deriv (fun q ↦ max (qStar j - q) 0 * H (contagionNodeX dx j, q))
          (contagionNodeQ dq l)))| ≤
      (1 / 2) * |v₀ * Real.cos θ₀| * Mxx * dx +
        (1 / 2) * gamma * ((qStar j - contagionNodeQ dq l) * Mqq + Mq) * dq := by
  set xj := contagionNodeX dx j
  set ql := contagionNodeQ dq l
  set fx : ℝ → ℝ := fun x ↦ H (x, ql)
  set fq : ℝ → ℝ := fun q ↦ H (xj, q)
  let hGrid : ℤ → ℤ → ℝ := fun k m ↦ H (contagionNodeX dx k, contagionNodeQ dq m)
  have hfx : ContDiff ℝ 2 fx := hH.comp (contDiff_id.prodMk contDiff_const)
  have hfq : ContDiff ℝ 2 fq := hH.comp (contDiff_const.prodMk contDiff_id)
  have hxj_pred : contagionNodeX dx (j - 1) = xj - dx := by linarith [contagionNodeX_sub_pred dx j]
  have hql_pred : contagionNodeQ dq (l - 1) = ql - dq := by linarith [contagionNodeQ_sub_pred dq l]
  have herr_x : |(fx xj - fx (xj - dx)) / dx - deriv fx xj| ≤ (1 / 2) * Mxx * dx :=
    abs_backwardDiff_sub_deriv_le hfx hdx (by rwa [← hxj_pred])
  have herr_qq : |(fq ql - fq (ql - dq)) / dq - deriv fq ql| ≤ (1 / 2) * Mqq * dq :=
    abs_backwardDiff_sub_deriv_le hfq hdq (by rwa [← hql_pred])
  have herr_q : |fq ql - fq (ql - dq)| ≤ Mq * dq := by
    have hfq1 : ContDiff ℝ 1 fq := hfq.of_le (by norm_num)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc (ql - dq) ql)
      (fun ζ _ ↦ hfq1.differentiable one_ne_zero ζ)
      (fun ζ hζ ↦ by rw [Real.norm_eq_abs]; exact hMq ζ (by rwa [hql_pred]))
      (convex_Icc (ql - dq) ql) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rwa [show ql - (ql - dq) = dq by ring, abs_of_pos hdq] at hmvt
  have hql_lt : ql < qStar j := by linarith [contagionHalfQ_eq_add_half dq l]
  have hderiv_max :
      deriv (fun q ↦ max (qStar j - q) 0 * fq q) ql = (qStar j - ql) * deriv fq ql - fq ql := by
    have heq_nhds : (fun q ↦ max (qStar j - q) 0 * fq q) =ᶠ[nhds ql]
        (fun q ↦ (qStar j - q) * fq q) := by
      filter_upwards [Iio_mem_nhds hql_lt] with q hq
      rw [Set.mem_Iio] at hq; rw [max_eq_left (by linarith)]
    rw [heq_nhds.deriv_eq]
    have hd_lin : HasDerivAt (fun q ↦ qStar j - q) (-1) ql := by
      simpa using (hasDerivAt_id ql).const_sub (qStar j)
    have hd_fq : HasDerivAt fq (deriv fq ql) ql :=
      ((hfq.of_le (by norm_num)).differentiable one_ne_zero ql).hasDerivAt
    change deriv ((fun q ↦ qStar j - q) * fq) ql = _
    rw [(hd_lin.mul hd_fq).deriv]; ring
  have hmax_hi : max (qStar j - contagionHalfQ dq l) 0 = qStar j - (ql + dq / 2) := by
    rw [max_eq_left (sub_nonneg.mpr hqActive), contagionHalfQ_eq_add_half]
  have hmax_lo : max (qStar j - contagionHalfQ dq (l - 1)) 0 = qStar j - (ql - dq / 2) := by
    have hlo_le : contagionHalfQ dq (l - 1) ≤ qStar j := by linarith [contagionHalfQ_sub_pred dq l]
    have hlo_eq : contagionHalfQ dq (l - 1) = ql - dq / 2 := by
      linarith [contagionHalfQ_sub_pred dq l, contagionHalfQ_eq_add_half dq l]
    rw [max_eq_left (sub_nonneg.mpr hlo_le), hlo_eq]
  have hq_flux_id :
      (contagionFluxQ qStar dq hGrid j l - contagionFluxQ qStar dq hGrid j (l - 1)) / dq -
        ((qStar j - ql) * deriv fq ql - fq ql) =
      (qStar j - ql) * ((fq ql - fq (ql - dq)) / dq - deriv fq ql) +
        (1 / 2) * (fq ql - fq (ql - dq)) := by
    rw [contagionFluxQ_def, contagionFluxQ_def, hmax_hi, hmax_lo]
    dsimp only [hGrid]
    rw [hql_pred]
    change ((qStar j - (ql + dq / 2)) * fq ql - (qStar j - (ql - dq / 2)) * fq (ql - dq)) / dq -
        ((qStar j - ql) * deriv fq ql - fq ql) = _
    field_simp [hdq.ne']; ring
  have hx_flux_id :
      (contagionFluxX (fun _ ↦ v₀) (fun _ ↦ θ₀) hGrid j l -
        contagionFluxX (fun _ ↦ v₀) (fun _ ↦ θ₀) hGrid (j - 1) l) / dx -
        v₀ * Real.cos θ₀ * deriv fx xj =
      (v₀ * Real.cos θ₀) * ((fx xj - fx (xj - dx)) / dx - deriv fx xj) := by
    rw [contagionFluxX_def, contagionFluxX_def]
    dsimp only [hGrid]
    rw [hxj_pred]
    change (v₀ * Real.cos θ₀ * fx xj - v₀ * Real.cos θ₀ * fx (xj - dx)) / dx -
        v₀ * Real.cos θ₀ * deriv fx xj = _
    field_simp [hdx.ne']
  rw [contagionSemiDiscreteRHS_def, hderiv_max]
  have htotal :
      -(((contagionFluxX (fun _ ↦ v₀) (fun _ ↦ θ₀) hGrid j l -
          contagionFluxX (fun _ ↦ v₀) (fun _ ↦ θ₀) hGrid (j - 1) l) / dx +
        gamma * ((contagionFluxQ qStar dq hGrid j l -
          contagionFluxQ qStar dq hGrid j (l - 1)) / dq))) -
      -(v₀ * Real.cos θ₀ * deriv fx xj + gamma * ((qStar j - ql) * deriv fq ql - fq ql)) =
      -((v₀ * Real.cos θ₀) * ((fx xj - fx (xj - dx)) / dx - deriv fx xj) +
        gamma * ((qStar j - ql) * ((fq ql - fq (ql - dq)) / dq - deriv fq ql) +
          (1 / 2) * (fq ql - fq (ql - dq)))) := by
    linarith [hx_flux_id, congrArg (gamma * ·) hq_flux_id]
  change |-(((contagionFluxX (fun _ ↦ v₀) (fun _ ↦ θ₀) hGrid j l -
        contagionFluxX (fun _ ↦ v₀) (fun _ ↦ θ₀) hGrid (j - 1) l) / dx +
      gamma * ((contagionFluxQ qStar dq hGrid j l -
        contagionFluxQ qStar dq hGrid j (l - 1)) / dq))) -
    -(v₀ * Real.cos θ₀ * deriv fx xj + gamma * ((qStar j - ql) * deriv fq ql - fq ql))| ≤ _
  rw [htotal, abs_neg]
  have hq_pos : 0 ≤ qStar j - ql := by linarith
  have h1 : |(v₀ * Real.cos θ₀) * ((fx xj - fx (xj - dx)) / dx - deriv fx xj)| ≤
      (1 / 2) * |v₀ * Real.cos θ₀| * Mxx * dx := by
    rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left herr_x (abs_nonneg (v₀ * Real.cos θ₀))]
  have h2 : |gamma * ((qStar j - ql) * ((fq ql - fq (ql - dq)) / dq - deriv fq ql) +
      (1 / 2) * (fq ql - fq (ql - dq)))| ≤
      (1 / 2) * gamma * ((qStar j - ql) * Mqq + Mq) * dq := by
    rw [abs_mul, abs_of_nonneg hgamma]
    have htri : |(qStar j - ql) * ((fq ql - fq (ql - dq)) / dq - deriv fq ql) +
        (1 / 2) * (fq ql - fq (ql - dq))| ≤
        (qStar j - ql) * ((1 / 2) * Mqq * dq) + (1 / 2) * (Mq * dq) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hq_pos]; exact mul_le_mul_of_nonneg_left herr_qq hq_pos
      · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left herr_q (by norm_num)
    linarith [mul_le_mul_of_nonneg_left htri hgamma]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Quantitative first-order consistency of `contagionSemiDiscreteRHS` in the inactive contagion
regime $q^*_j \le q_{l - 1/2}$. -/
theorem abs_contagionSemiDiscreteRHS_sub_pde_le_inactive {H : ℝ × ℝ → ℝ}
    {dx dq gamma v₀ θ₀ Mxx : ℝ} {qStar : ℤ → ℝ} {j l : ℤ}
    (hH : ContDiff ℝ 2 H) (hdx : 0 < dx) (hdq : 0 < dq)
    (hqInactive : qStar j ≤ contagionHalfQ dq (l - 1))
    (hMxx : ∀ ξ ∈ Set.Icc (contagionNodeX dx (j - 1)) (contagionNodeX dx j),
      |deriv (deriv (fun x ↦ H (x, contagionNodeQ dq l))) ξ| ≤ Mxx) :
    |contagionSemiDiscreteRHS dx dq gamma (fun _ ↦ v₀) (fun _ ↦ θ₀) qStar
        (fun k m ↦ H (contagionNodeX dx k, contagionNodeQ dq m)) j l -
      (-(v₀ * Real.cos θ₀ * deriv (fun x ↦ H (x, contagionNodeQ dq l)) (contagionNodeX dx j) +
        gamma * deriv (fun q ↦ max (qStar j - q) 0 * H (contagionNodeX dx j, q))
          (contagionNodeQ dq l)))| ≤
      (1 / 2) * |v₀ * Real.cos θ₀| * Mxx * dx := by
  set xj := contagionNodeX dx j
  set ql := contagionNodeQ dq l
  set fx : ℝ → ℝ := fun x ↦ H (x, ql)
  have hfx : ContDiff ℝ 2 fx := hH.comp (contDiff_id.prodMk contDiff_const)
  have hxj_pred : contagionNodeX dx (j - 1) = xj - dx := by linarith [contagionNodeX_sub_pred dx j]
  have herr_x : |(fx xj - fx (xj - dx)) / dx - deriv fx xj| ≤ (1 / 2) * Mxx * dx :=
    abs_backwardDiff_sub_deriv_le hfx hdx (by rwa [← hxj_pred])
  have hq_lt_ql : qStar j < ql := by
    linarith [contagionHalfQ_sub_pred dq l, contagionHalfQ_eq_add_half dq l]
  have hderiv_zero : deriv (fun q ↦ max (qStar j - q) 0 * H (xj, q)) ql = 0 := by
    have heq_nhds : (fun q ↦ max (qStar j - q) 0 * H (xj, q)) =ᶠ[nhds ql] (fun _ ↦ 0) := by
      filter_upwards [Ioi_mem_nhds hq_lt_ql] with q hq
      rw [Set.mem_Ioi] at hq; rw [max_eq_right (by linarith), zero_mul]
    rw [heq_nhds.deriv_eq, deriv_const]
  have hflux_hi :
      contagionFluxQ qStar dq (fun k m ↦ H (contagionNodeX dx k, contagionNodeQ dq m)) j l = 0 :=
    contagionFluxQ_eq_zero_of_le _ (hqInactive.trans (by linarith [contagionHalfQ_sub_pred dq l]))
  have hflux_lo :
      contagionFluxQ qStar dq
        (fun k m ↦ H (contagionNodeX dx k, contagionNodeQ dq m)) j (l - 1) = 0 :=
    contagionFluxQ_eq_zero_of_le _ hqInactive
  rw [contagionSemiDiscreteRHS_def, hflux_hi, hflux_lo, sub_zero, zero_div, mul_zero, add_zero,
    hderiv_zero, mul_zero, add_zero, contagionFluxX_def, contagionFluxX_def, hxj_pred]
  have hx_id :
      -((v₀ * Real.cos θ₀ * fx xj - v₀ * Real.cos θ₀ * fx (xj - dx)) / dx) -
        -(v₀ * Real.cos θ₀ * deriv fx xj) =
      -((v₀ * Real.cos θ₀) * ((fx xj - fx (xj - dx)) / dx - deriv fx xj)) := by
    field_simp [hdx.ne']; ring
  change |-((v₀ * Real.cos θ₀ * fx xj - v₀ * Real.cos θ₀ * fx (xj - dx)) / dx) -
      -(v₀ * Real.cos θ₀ * deriv fx xj)| ≤ _
  rw [hx_id, abs_neg, abs_mul]
  linarith [mul_le_mul_of_nonneg_left herr_x (abs_nonneg (v₀ * Real.cos θ₀))]

end UpwindAndEuler

/-! ### 3. Section 3.2 Narrow-Corridor Benchmark and Initial Conditions -/

section CorridorBenchmark

/-- Exact CFL step $\Delta t_{\mathrm{CFL}} = 1 / 20000$ for the narrow-corridor mesh
$(\Delta x, \Delta q) = (1 / 10, 1 / 100)$ with $v_{\max} = 1$, $\gamma = 100$, and
$q_{\max} = 1$. -/
theorem contagionCFLStep_corridor_gamma100 :
    contagionCFLStep (1 / 10) (1 / 100) 1 100 1 = 1 / 20000 := by
  rw [contagionCFLStep_def]; norm_num

/-- Exact CFL step $\Delta t_{\mathrm{CFL}} = 1 / 10000$ for the narrow-corridor mesh
$(\Delta x, \Delta q) = (1 / 10, 1 / 100)$ with $v_{\max} = 1$, $\gamma = 50$, and
$q_{\max} = 1$. -/
theorem contagionCFLStep_corridor_gamma50 :
    contagionCFLStep (1 / 10) (1 / 100) 1 50 1 = 1 / 10000 := by
  rw [contagionCFLStep_def]; norm_num

/-- Verification of `SatisfiesContagionCFL` for $(\Delta t, \Delta x, \Delta q) =
(1 / 20000, 1 / 10, 1 / 100)$ with $v_{\max} = 1$, $\gamma = 100$, and $q_{\max} = 1$. -/
theorem satisfiesContagionCFL_corridor_gamma100 :
    SatisfiesContagionCFL (1 / 20000) (1 / 10) (1 / 100) 1 100 1 := by
  rw [satisfiesContagionCFL_iff]; norm_num

/-- Verification of `SatisfiesContagionCFL` for $(\Delta t, \Delta x, \Delta q) =
(1 / 10000, 1 / 10, 1 / 100)$ with $v_{\max} = 1$, $\gamma = 50$, and $q_{\max} = 1$. -/
theorem satisfiesContagionCFL_corridor_gamma50 :
    SatisfiesContagionCFL (1 / 10000) (1 / 10) (1 / 100) 1 50 1 := by
  rw [satisfiesContagionCFL_iff]; norm_num

/-- Forward-Euler stencil positivity budget on $(\Delta x, \Delta q) = (1 / 10, 1 / 100)$ across
all four narrow-corridor regimes ($\gamma \in \{100, 50\}$ and $v \in \{0, 1\}$ with $\theta = 0$).
-/
theorem corridor_all_four_regimes_positivity_budget :
    (((1 / 20000 : ℝ) / (1 / 10)) * (0 * Real.cos 0) +
        100 * ((1 / 20000 : ℝ) / (1 / 100)) * 1 ≤ 1) ∧
      (((1 / 10000 : ℝ) / (1 / 10)) * (0 * Real.cos 0) +
        50 * ((1 / 10000 : ℝ) / (1 / 100)) * 1 ≤ 1) ∧
      (((1 / 20000 : ℝ) / (1 / 10)) * (1 * Real.cos 0) +
        100 * ((1 / 20000 : ℝ) / (1 / 100)) * 1 ≤ 1) ∧
      (((1 / 10000 : ℝ) / (1 / 10)) * (1 * Real.cos 0) +
        50 * ((1 / 10000 : ℝ) / (1 / 100)) * 1 ≤ 1) := by
  rw [Real.cos_zero]; norm_num

/-- Forward-Euler density nonnegativity across all four narrow-corridor regimes
($\gamma \in \{100, 50\}$, $v \in \{0, 1\}$, $\theta = 0$) at $l \ge 0$ whenever $q^*_j \le 1$ and
$h \ge 0$. -/
theorem corridor_all_four_regimes_euler_nonneg {qStar : ℤ → ℝ} {h : ℤ → ℤ → ℝ} {j l : ℤ}
    (hq : qStar j ≤ 1) (hl : 0 ≤ l) (hh : ∀ k m, 0 ≤ h k m) :
    0 ≤ contagionEulerStep (1 / 20000) (1 / 10) (1 / 100) 100
        (fun _ ↦ 0) (fun _ ↦ 0) qStar h j l ∧
      0 ≤ contagionEulerStep (1 / 10000) (1 / 10) (1 / 100) 50
        (fun _ ↦ 0) (fun _ ↦ 0) qStar h j l ∧
      0 ≤ contagionEulerStep (1 / 20000) (1 / 10) (1 / 100) 100
        (fun _ ↦ 1) (fun _ ↦ 0) qStar h j l ∧
      0 ≤ contagionEulerStep (1 / 10000) (1 / 10) (1 / 100) 50
        (fun _ ↦ 1) (fun _ ↦ 0) qStar h j l :=
  ⟨satisfiesContagionCFL_corridor_gamma100.contagionEulerStep_nonneg (by norm_num)
      (fun _ ↦ by simp) (by simp) hq hl hh,
    satisfiesContagionCFL_corridor_gamma50.contagionEulerStep_nonneg (by norm_num)
      (fun _ ↦ by simp) (by simp) hq hl hh,
    satisfiesContagionCFL_corridor_gamma100.contagionEulerStep_nonneg (by norm_num)
      (fun _ ↦ by simp) (by simp) hq hl hh,
    satisfiesContagionCFL_corridor_gamma50.contagionEulerStep_nonneg (by norm_num)
      (fun _ ↦ by simp) (by simp) hq hl hh⟩

/-- Narrow-corridor initial sickness profile `IC1`: $q = 0$ on $(4, 6)$ and $q = 1$ outside. -/
noncomputable def corridorIC1Profile (x : ℝ) : ℝ := if x ∈ Set.Ioo 4 6 then 0 else 1

/-- Narrow-corridor initial sickness profile `IC2`: $q = 0$ on $(2, 8)$ and $q = 1$ outside. -/
noncomputable def corridorIC2Profile (x : ℝ) : ℝ := if x ∈ Set.Ioo 2 8 then 0 else 1

/-- Uncertain two-point mixture expectation ($60\%$ `qBase`, $40\%$ `qAlt`) for `IC1-bis` and
`IC2-bis`. -/
noncomputable def corridorICBisMean (qAlt : ℝ → ℝ) (qBase : ℝ → ℝ) (x : ℝ) : ℝ :=
  (3 / 5) * qBase x + (2 / 5) * qAlt x

theorem corridorIC1Profile_def (x : ℝ) :
    corridorIC1Profile x = if x ∈ Set.Ioo 4 6 then 0 else 1 := rfl

theorem corridorIC2Profile_def (x : ℝ) :
    corridorIC2Profile x = if x ∈ Set.Ioo 2 8 then 0 else 1 := rfl

theorem corridorICBisMean_def (qAlt qBase : ℝ → ℝ) (x : ℝ) :
    corridorICBisMean qAlt qBase x = (3 / 5) * qBase x + (2 / 5) * qAlt x := rfl

/-- `corridorIC1Profile` takes values in $[0, 1]$ everywhere on $\mathbb{R}$. -/
theorem corridorIC1Profile_mem_Icc (x : ℝ) : corridorIC1Profile x ∈ Set.Icc 0 1 := by
  rw [corridorIC1Profile_def]; split_ifs <;> simp

/-- `corridorIC2Profile` takes values in $[0, 1]$ everywhere on $\mathbb{R}$. -/
theorem corridorIC2Profile_mem_Icc (x : ℝ) : corridorIC2Profile x ∈ Set.Icc 0 1 := by
  rw [corridorIC2Profile_def]; split_ifs <;> simp

/-- Pointwise dominance $\mathrm{IC2}(x) \le \mathrm{IC1}(x)$ across $\mathbb{R}$. -/
theorem corridorIC2Profile_le_corridorIC1Profile (x : ℝ) :
    corridorIC2Profile x ≤ corridorIC1Profile x := by
  rw [corridorIC2Profile_def, corridorIC1Profile_def]
  by_cases h1 : x ∈ Set.Ioo (4 : ℝ) 6
  · have h2 : x ∈ Set.Ioo (2 : ℝ) 8 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
    simp [h1, h2]
  · by_cases h2 : x ∈ Set.Ioo (2 : ℝ) 8 <;> simp [h1, h2]

/-- Reflection symmetry of `corridorIC1Profile` across the corridor midpoint $x = 5$. -/
@[simp, grind =]
theorem corridorIC1Profile_ten_sub (x : ℝ) :
    corridorIC1Profile (10 - x) = corridorIC1Profile x := by
  rw [corridorIC1Profile_def, corridorIC1Profile_def]
  have hiff : 10 - x ∈ Set.Ioo (4 : ℝ) 6 ↔ x ∈ Set.Ioo (4 : ℝ) 6 := by
    simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Set.Ioo (4 : ℝ) 6 <;> simp [hx, hiff]

/-- Reflection symmetry of `corridorIC2Profile` across the corridor midpoint $x = 5$. -/
@[simp, grind =]
theorem corridorIC2Profile_ten_sub (x : ℝ) :
    corridorIC2Profile (10 - x) = corridorIC2Profile x := by
  rw [corridorIC2Profile_def, corridorIC2Profile_def]
  have hiff : 10 - x ∈ Set.Ioo (2 : ℝ) 8 ↔ x ∈ Set.Ioo (2 : ℝ) 8 := by
    simp only [Set.mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Set.Ioo (2 : ℝ) 8 <;> simp [hx, hiff]

/-- Convexity preservation for `corridorICBisMean` on $[0, 1]$. -/
theorem corridorICBisMean_mem_Icc {qAlt qBase : ℝ → ℝ} {x : ℝ}
    (hBase : qBase x ∈ Set.Icc 0 1) (hAlt : qAlt x ∈ Set.Icc 0 1) :
    corridorICBisMean qAlt qBase x ∈ Set.Icc 0 1 := by
  rw [corridorICBisMean_def, Set.mem_Icc]; rw [Set.mem_Icc] at hBase hAlt
  constructor <;> linarith

@[simp, grind =]
theorem corridorICBisMean_self (qBase : ℝ → ℝ) (x : ℝ) :
    corridorICBisMean qBase qBase x = qBase x := by rw [corridorICBisMean_def]; ring

/-- Continuum Cauchy-kernel weighted surrounding sickness on $[0, 10]$. -/
noncomputable def corridorQStar (R : ℝ) (qProf : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y in (0 : ℝ)..10, (R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) * qProf y) /
    (∫ y in (0 : ℝ)..10, (R / (((x - y) ^ 2 + R ^ 2) * Real.pi)))

theorem corridorQStar_def (R : ℝ) (qProf : ℝ → ℝ) (x : ℝ) :
    corridorQStar R qProf x =
      (∫ y in (0 : ℝ)..10, (R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) * qProf y) /
        (∫ y in (0 : ℝ)..10, (R / (((x - y) ^ 2 + R ^ 2) * Real.pi))) := rfl

private lemma continuous_corridorKernel {R : ℝ} (hR : 0 < R) (x : ℝ) :
    Continuous (fun y : ℝ ↦ R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) :=
  continuous_const.div
    ((((continuous_const.sub continuous_id).pow 2).add continuous_const).mul continuous_const)
    fun _ ↦ mul_ne_zero (by positivity) Real.pi_pos.ne'

/-- Closed-form $\arctan$ evaluation of the Cauchy contagion kernel integral over $a..b$ for
$R > 0$. -/
theorem integral_corridorKernel_eq_arctan {R : ℝ} (hR : 0 < R) (a b x : ℝ) :
    (∫ y in a..b, R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) =
      (Real.arctan ((b - x) / R) - Real.arctan ((a - x) / R)) / Real.pi := by
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun z ↦ Real.arctan ((z - x) / R) / Real.pi)
        (R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) y := by
    intro y _
    have hlin : HasDerivAt (fun z ↦ (z - x) / R) (1 / R) y := by
      simpa [one_div] using ((hasDerivAt_id y).sub (hasDerivAt_const y x)).div_const R
    refine (hlin.arctan.div_const Real.pi).congr_deriv ?_
    have hden1 : (y - x) ^ 2 + R ^ 2 ≠ 0 := by positivity
    have hden2 : (x - y) ^ 2 + R ^ 2 ≠ 0 := by positivity
    field_simp [hR.ne', hden1, hden2, Real.pi_pos.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_corridorKernel hR x).intervalIntegrable a b)]; ring

/-- Strict positivity of the Cauchy contagion kernel integral over any $a < b$ for $R > 0$. -/
theorem integral_corridorKernel_pos {R : ℝ} (hR : 0 < R) (a b : ℝ) (hab : a < b) (x : ℝ) :
    0 < ∫ y in a..b, R / (((x - y) ^ 2 + R ^ 2) * Real.pi) := by
  rw [integral_corridorKernel_eq_arctan hR a b x]
  exact div_pos
    (sub_pos.mpr (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hR))) Real.pi_pos

/-- Reflection symmetry of `corridorQStar` across $x = 5$ for any symmetric profile
$q_{\mathrm{prof}}(10 - y) = q_{\mathrm{prof}}(y)$. -/
theorem corridorQStar_ten_sub_of_symm (R : ℝ) {qProf : ℝ → ℝ}
    (hsym : ∀ y, qProf (10 - y) = qProf y) (x : ℝ) :
    corridorQStar R qProf (10 - x) = corridorQStar R qProf x := by
  rw [corridorQStar_def, corridorQStar_def]
  have hnum :
      (∫ y in (0 : ℝ)..10, (R / ((((10 - x) - y) ^ 2 + R ^ 2) * Real.pi)) * qProf y) =
        ∫ y in (0 : ℝ)..10, (R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) * qProf y := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun z ↦ (R / (((x - z) ^ 2 + R ^ 2) * Real.pi)) * qProf z) (10 : ℝ) (a := 0) (b := 10)
    rw [sub_self, sub_zero] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [hsym y]; congr 3; ring
  have hden :
      (∫ y in (0 : ℝ)..10, R / ((((10 - x) - y) ^ 2 + R ^ 2) * Real.pi)) =
        ∫ y in (0 : ℝ)..10, R / (((x - y) ^ 2 + R ^ 2) * Real.pi) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun z ↦ R / (((x - z) ^ 2 + R ^ 2) * Real.pi)) (10 : ℝ) (a := 0) (b := 10)
    rw [sub_self, sub_zero] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun y _ ↦ by congr 2; ring
  rw [hnum, hden]

/-- Reflection symmetry of `corridorQStar` for `IC1` across the corridor midpoint $x = 5$. -/
@[simp, grind =]
theorem corridorQStar_IC1_symm (R x : ℝ) :
    corridorQStar R corridorIC1Profile (10 - x) = corridorQStar R corridorIC1Profile x :=
  corridorQStar_ten_sub_of_symm R corridorIC1Profile_ten_sub x

/-- Reflection symmetry of `corridorQStar` for `IC2` across the corridor midpoint $x = 5$. -/
@[simp, grind =]
theorem corridorQStar_IC2_symm (R x : ℝ) :
    corridorQStar R corridorIC2Profile (10 - x) = corridorQStar R corridorIC2Profile x :=
  corridorQStar_ten_sub_of_symm R corridorIC2Profile_ten_sub x

private lemma integral_kernel_mul_cut_zero_ten {R c d : ℝ} (hR : 0 < R)
    (h0c : 0 ≤ c) (hcd : c ≤ d) (hd10 : d ≤ 10) (x : ℝ) :
    (∫ y in (0 : ℝ)..10,
        (R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) * (if y ∈ Set.Ioo c d then 0 else 1)) =
      (∫ y in (0 : ℝ)..c, R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) +
        ∫ y in d..10, R / (((x - y) ^ 2 + R ^ 2) * Real.pi) := by
  let K : ℝ → ℝ := fun y ↦ R / (((x - y) ^ 2 + R ^ 2) * Real.pi)
  let F : ℝ → ℝ := fun y ↦ K y * (if y ∈ Set.Ioo c d then 0 else 1)
  have hK : ∀ a b, IntervalIntegrable K MeasureTheory.volume a b :=
    fun a b ↦ (continuous_corridorKernel hR x).intervalIntegrable a b
  have hEqL : Set.EqOn F K (Set.uIcc 0 c) := fun y hy ↦ by
    rw [Set.uIcc_of_le h0c] at hy
    dsimp only [F]
    split_ifs with h
    · exfalso; linarith [hy.2, h.1]
    · exact mul_one _
  have hEqR : Set.EqOn F K (Set.uIcc d 10) := fun y hy ↦ by
    rw [Set.uIcc_of_le hd10] at hy
    dsimp only [F]
    split_ifs with h
    · exfalso; linarith [hy.1, h.2]
    · exact mul_one _
  have hAeM : ∀ᵐ y ∂MeasureTheory.volume, y ∈ Set.uIoc c d → F y = 0 := by
    rw [Set.uIoc_of_le hcd]
    have hdiff : ∀ᵐ y ∂MeasureTheory.volume, y ≠ d := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [hdiff] with y hyd hy_mem
    have hy_oo : y ∈ Set.Ioo c d := ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hyd⟩
    dsimp only [F]
    split_ifs
    exact mul_zero _
  have hintL : IntervalIntegrable F MeasureTheory.volume 0 c :=
    (hK 0 c).congr fun y hy ↦ (hEqL (Set.Ioc_subset_Icc_self hy)).symm
  have hintM : IntervalIntegrable F MeasureTheory.volume c d :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (hAeM.mono fun _ h hy ↦ (h hy).symm))
  have hintR : IntervalIntegrable F MeasureTheory.volume d 10 :=
    (hK d 10).congr fun y hy ↦ (hEqR (Set.Ioc_subset_Icc_self hy)).symm
  have hsplit1 : (∫ y in (0 : ℝ)..10, F y) = (∫ y in (0 : ℝ)..d, F y) + ∫ y in d..10, F y :=
    (intervalIntegral.integral_add_adjacent_intervals (hintL.trans hintM) hintR).symm
  have hsplit2 : (∫ y in (0 : ℝ)..d, F y) = (∫ y in (0 : ℝ)..c, F y) + ∫ y in c..d, F y :=
    (intervalIntegral.integral_add_adjacent_intervals hintL hintM).symm
  have hmid : (∫ y in c..d, F y) = 0 := by
    rw [intervalIntegral.integral_congr_ae hAeM, intervalIntegral.integral_zero]
  rw [hsplit1, hsplit2, intervalIntegral.integral_congr hEqL, hmid, add_zero,
    intervalIntegral.integral_congr hEqR]

private lemma corridorQStar_cut_eq_arctan {R c d : ℝ} (hR : 0 < R)
    (h0c : 0 ≤ c) (hcd : c ≤ d) (hd10 : d ≤ 10) (x : ℝ) :
    corridorQStar R (fun y ↦ if y ∈ Set.Ioo c d then 0 else 1) x =
      1 - (Real.arctan ((d - x) / R) - Real.arctan ((c - x) / R)) /
        (Real.arctan ((10 - x) / R) - Real.arctan (-x / R)) := by
  let K : ℝ → ℝ := fun y ↦ R / (((x - y) ^ 2 + R ^ 2) * Real.pi)
  have hK : ∀ a b, IntervalIntegrable K MeasureTheory.volume a b :=
    fun a b ↦ (continuous_corridorKernel hR x).intervalIntegrable a b
  have hnum := integral_kernel_mul_cut_zero_ten hR h0c hcd hd10 x
  have hden_split : (∫ y in (0 : ℝ)..10, K y) =
      (∫ y in (0 : ℝ)..c, K y) + (∫ y in c..d, K y) + ∫ y in d..10, K y := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hK 0 c) (hK c d),
      intervalIntegral.integral_add_adjacent_intervals (hK 0 d) (hK d 10)]
  have hden_pos : 0 < ∫ y in (0 : ℝ)..10, K y :=
    integral_corridorKernel_pos hR 0 10 (by norm_num) x
  rw [corridorQStar_def]
  change (∫ y in (0 : ℝ)..10, K y * (if y ∈ Set.Ioo c d then 0 else 1)) /
      (∫ y in (0 : ℝ)..10, K y) = _
  rw [hnum]
  have hratio : ((∫ y in (0 : ℝ)..c, K y) + ∫ y in d..10, K y) /
      (∫ y in (0 : ℝ)..10, K y) =
      1 - (∫ y in c..d, K y) / (∫ y in (0 : ℝ)..10, K y) := by
    field_simp [hden_pos.ne']; linarith [hden_split]
  rw [hratio, integral_corridorKernel_eq_arctan hR c d x,
    integral_corridorKernel_eq_arctan hR 0 10 x]
  simp only [zero_sub]; congr 1; field_simp [Real.pi_pos.ne']

/-- Closed-form $\arctan$ formula for `corridorQStar R corridorIC1Profile x` when $R > 0$. -/
theorem corridorQStar_IC1_eq_arctan {R : ℝ} (hR : 0 < R) (x : ℝ) :
    corridorQStar R corridorIC1Profile x =
      1 - (Real.arctan ((6 - x) / R) - Real.arctan ((4 - x) / R)) /
        (Real.arctan ((10 - x) / R) - Real.arctan (-x / R)) :=
  corridorQStar_cut_eq_arctan hR (by norm_num) (by norm_num) (by norm_num) x

/-- Closed-form $\arctan$ formula for `corridorQStar R corridorIC2Profile x` when $R > 0$. -/
theorem corridorQStar_IC2_eq_arctan {R : ℝ} (hR : 0 < R) (x : ℝ) :
    corridorQStar R corridorIC2Profile x =
      1 - (Real.arctan ((8 - x) / R) - Real.arctan ((2 - x) / R)) /
        (Real.arctan ((10 - x) / R) - Real.arctan (-x / R)) :=
  corridorQStar_cut_eq_arctan hR (by norm_num) (by norm_num) (by norm_num) x

/-- Strict positivity $0 < q^*_{\mathrm{IC2}}(x)$ everywhere on $\mathbb{R}$ for $R > 0$. -/
theorem corridorQStar_IC2_pos {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 < corridorQStar R corridorIC2Profile x := by
  have hnum := integral_kernel_mul_cut_zero_ten hR (c := 2) (d := 8) (by norm_num) (by norm_num)
    (by norm_num) x
  have h1 := integral_corridorKernel_pos hR 0 2 (by norm_num) x
  have h2 := integral_corridorKernel_pos hR 8 10 (by norm_num) x
  have hden := integral_corridorKernel_pos hR 0 10 (by norm_num) x
  rw [corridorQStar_def]
  refine div_pos ?_ hden
  dsimp only [corridorIC2Profile]
  rw [hnum]; linarith

/-- Strict pointwise exposure dominance $q^*_{\mathrm{IC2}}(x) < q^*_{\mathrm{IC1}}(x)$ for every
$x \in \mathbb{R}$ and $R > 0$. -/
theorem corridorQStar_IC2_lt_IC1 {R : ℝ} (hR : 0 < R) (x : ℝ) :
    corridorQStar R corridorIC2Profile x < corridorQStar R corridorIC1Profile x := by
  rw [corridorQStar_IC2_eq_arctan hR x, corridorQStar_IC1_eq_arctan hR x]
  have hden : 0 < Real.arctan ((10 - x) / R) - Real.arctan (-x / R) :=
    sub_pos.mpr (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hR))
  have hhi : Real.arctan ((6 - x) / R) < Real.arctan ((8 - x) / R) :=
    Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hR)
  have hlo : Real.arctan ((2 - x) / R) < Real.arctan ((4 - x) / R) :=
    Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hR)
  linarith [div_lt_div_of_pos_right (show Real.arctan ((6 - x) / R) - Real.arctan ((4 - x) / R) <
    Real.arctan ((8 - x) / R) - Real.arctan ((2 - x) / R) by linarith) hden]

/-- Strict upper bound $q^*_{\mathrm{IC1}}(x) < 1$ everywhere on $\mathbb{R}$ for $R > 0$. -/
theorem corridorQStar_IC1_lt_one {R : ℝ} (hR : 0 < R) (x : ℝ) :
    corridorQStar R corridorIC1Profile x < 1 := by
  rw [corridorQStar_IC1_eq_arctan hR x]
  have hnum : 0 < Real.arctan ((6 - x) / R) - Real.arctan ((4 - x) / R) :=
    sub_pos.mpr (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hR))
  have hden : 0 < Real.arctan ((10 - x) / R) - Real.arctan (-x / R) :=
    sub_pos.mpr (Real.arctan_strictMono (div_lt_div_of_pos_right (by linarith) hR))
  linarith [div_pos hnum hden]

/-- Unit-radius ($R = 1$) strict exposure ordering
$0 < q^*_{\mathrm{IC2}}(x) < q^*_{\mathrm{IC1}}(x) < 1$ for every $x \in \mathbb{R}$. -/
theorem corridorQStar_one_strict_chain (x : ℝ) :
    0 < corridorQStar 1 corridorIC2Profile x ∧
      corridorQStar 1 corridorIC2Profile x < corridorQStar 1 corridorIC1Profile x ∧
      corridorQStar 1 corridorIC1Profile x < 1 :=
  ⟨corridorQStar_IC2_pos one_pos x, corridorQStar_IC2_lt_IC1 one_pos x,
    corridorQStar_IC1_lt_one one_pos x⟩

/-- Exact corridor-center ($x = 5$, $R = 1$) surrounding sickness for `IC1`:
$q^*_{\mathrm{IC1}}(5) = 1 - \pi / (4\,\arctan 5)$. -/
theorem corridorQStar_one_IC1_at_five :
    corridorQStar 1 corridorIC1Profile 5 = 1 - Real.pi / (4 * Real.arctan 5) := by
  rw [corridorQStar_IC1_eq_arctan one_pos 5]
  norm_num [Real.arctan_neg, Real.arctan_one]; ring

/-- Exact corridor-center ($x = 5$, $R = 1$) surrounding sickness for `IC2`:
$q^*_{\mathrm{IC2}}(5) = 1 - \arctan 3 / \arctan 5$. -/
theorem corridorQStar_one_IC2_at_five :
    corridorQStar 1 corridorIC2Profile 5 = 1 - Real.arctan 3 / Real.arctan 5 := by
  rw [corridorQStar_IC2_eq_arctan one_pos 5]
  have h5 : Real.arctan 5 ≠ 0 := (Real.arctan_pos.mpr (by norm_num)).ne'
  norm_num [Real.arctan_neg]; field_simp [h5]

end CorridorBenchmark

end Papers.arxiv_2103_15151
