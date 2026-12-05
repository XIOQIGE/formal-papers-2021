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

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Dynamic Space-Time Meshes, Adjoint Transport, and Weak GEL DG Formulation

One-dimensional mesh partitions, dynamic space-time trapezoids, frozen-velocity and affine
Eulerian-Lagrangian adjoint equations, relative Lax-Friedrichs fluxes, continuous space-time weak
generalized Eulerian-Lagrangian discontinuous Galerkin (GEL DG) identities, and the inflow
ghost-cell characteristic Green formula from `arXiv:2102.11383v1` (*A Generalized
Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems*, Xue Hong and Jing-Mei
Qiu).

## Main declarations

* **1D meshes**: `MeshPartition1D`, `MeshPartition1D.leftDomain`, `MeshPartition1D.rightDomain`,
  `MeshPartition1D.domainLength`, `MeshPartition1D.cellLeft`, `MeshPartition1D.cellRight`,
  `MeshPartition1D.cellCenter`, `MeshPartition1D.cellWidth`, `MeshPartition1D.cellInterval`,
  `MeshPartition1D.maxCellWidth`, `MeshPartition1D.sum_cellWidth`,
  `MeshPartition1D.intervalIntegral_sum_cells`, `MeshPartition1D.uniform`.
* **Dynamic partitions**: `DynamicMesh1D`, `DynamicMesh1D.dt`, `DynamicMesh1D.dynNode`,
  `DynamicMesh1D.dynLeft`, `DynamicMesh1D.dynRight`, `DynamicMesh1D.dynCellWidth`,
  `DynamicMesh1D.upstreamNode`, `DynamicMesh1D.upstreamLeft`, `DynamicMesh1D.upstreamRight`,
  `DynamicMesh1D.upstreamCellWidth`, `DynamicMesh1D.dynCellWidth_pos_of_upstream_pos`,
  `DynamicMesh1D.IsPeriodicVel`, `DynamicMesh1D.sum_upstream_intervalIntegral_periodic`,
  `DynamicMesh1D.refToDyn`, `DynamicMesh1D.dynToRef`, `DynamicMesh1D.intervalIntegral_dyn_eq_ref`,
  `DynamicMesh1D.eldgAdjointVel`, `DynamicMesh1D.hasDerivAt_refToDyn_t`.
* **Adjoint domains & hyperbolic systems**: `DynamicMesh1D.adjointExtLeft`,
  `DynamicMesh1D.adjointExtRight`, `DynamicMesh1D.adjointExtInterval`,
  `DynamicMesh1D.cellInterval_subset_adjointExt`, `DynamicMesh1D.characteristicFoot_mem_adjointExt`,
  `geldgAdjointSol`, `geldgAdjointSol_pde`, `deriv_geldgAdjointSol_pde`,
  `hyperbolic_system_frozen_adjoint_identity`, `deriv_hyperbolic_system_frozen_adjoint`.
* **Relative Lax-Friedrichs flux & weak GEL DG**: `relTransportFlux`, `relLaxFriedrichsFlux`,
  `relLaxFriedrichsFlux_consistent`, `relLaxFriedrichsFlux_eq_avg_sub_jump`,
  `relLaxFriedrichsFlux_mono`, `DynamicMesh1D.hasDerivWithinAt_weak_geldg`,
  `DynamicMesh1D.integral_weak_geldg`, `DynamicMesh1D.hasDerivWithinAt_weak_geldg_ref`,
  `DynamicMesh1D.integral_weak_geldg_adjointSol`.
* **Inflow ghost-cell Green formula**: `inflow_ghost_characteristic_green`,
  `inflow_ghost_characteristic_green_witness`.

## Source correspondence

* `intro_1.tex:18-26`: `hyperbolic_system_frozen_adjoint_identity`,
  `deriv_hyperbolic_system_frozen_adjoint`.
* `algorithm_Q1.tex:11-14`: `MeshPartition1D`, `MeshPartition1D.uniform`.
* `algorithm_Q1.tex:19-22, 167, 206, 1063-1066` (`\label{eq: alpha_def1}`): `DynamicMesh1D`,
  `DynamicMesh1D.refToDyn`, `DynamicMesh1D.dynToRef`, `DynamicMesh1D.eldgAdjointVel`,
  `DynamicMesh1D.hasDerivAt_refToDyn_t`.
* `algorithm_Q1.tex:112-126, 198-201` (`\label{eq: adjoint_new}`, `\label{eq: test function_t}`):
  `DynamicMesh1D.adjointExtLeft`, `DynamicMesh1D.adjointExtRight`,
  `DynamicMesh1D.characteristicFoot_mem_adjointExt`, `geldgAdjointSol`, `geldgAdjointSol_pde`.
* `algorithm_Q1.tex:132-188, 1295` (`\label{eq: int}`, `\label{mol_2}`, `\label{mol_4}`):
  `relTransportFlux`, `relLaxFriedrichsFlux`, `DynamicMesh1D.hasDerivWithinAt_weak_geldg`,
  `DynamicMesh1D.integral_weak_geldg`, `DynamicMesh1D.hasDerivWithinAt_weak_geldg_ref`.
* `algorithm_Q1.tex:698-728` (`\label{eq: inflow_u}`, `\label{final-value}`):
  `inflow_ghost_characteristic_green`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace Papers.arxiv_2102_11383

private lemma affine_mem_Icc_of_endpoints {t₁ t₂ t v₁ v₂ v : ℝ} (ht₁₂ : t₁ < t₂)
    (ht : t ∈ Icc t₁ t₂) (hid : (t₂ - t₁) * v = (t₂ - t) * v₁ + (t - t₁) * v₂) :
    min v₁ v₂ ≤ v ∧ v ≤ max v₁ v₂ := by
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  have ha : 0 ≤ t₂ - t := sub_nonneg.mpr ht.2
  have hb : 0 ≤ t - t₁ := sub_nonneg.mpr ht.1
  have hlow₁ := mul_le_mul_of_nonneg_left (min_le_left v₁ v₂) ha
  have hlow₂ := mul_le_mul_of_nonneg_left (min_le_right v₁ v₂) hb
  have hhigh₁ := mul_le_mul_of_nonneg_left (le_max_left v₁ v₂) ha
  have hhigh₂ := mul_le_mul_of_nonneg_left (le_max_right v₁ v₂) hb
  have hsumL : (t₂ - t₁) * min v₁ v₂ = (t₂ - t) * min v₁ v₂ + (t - t₁) * min v₁ v₂ := by ring
  have hsumR : (t₂ - t₁) * max v₁ v₂ = (t₂ - t) * max v₁ v₂ + (t - t₁) * max v₁ v₂ := by ring
  exact ⟨le_of_mul_le_mul_left (by linarith) hdt, le_of_mul_le_mul_left (by linarith) hdt⟩

private lemma sum_intervalIntegral_nodes_aux {N : ℕ} (x : Fin (N + 1) → ℝ) {f : ℝ → ℝ}
    (hf : ∀ j : Fin N, IntervalIntegrable f volume (x j.castSucc) (x j.succ)) :
    ((∑ j : Fin N, ∫ s in x j.castSucc..x j.succ, f s) = ∫ s in x 0..x (Fin.last N), f s) ∧
      IntervalIntegrable f volume (x 0) (x (Fin.last N)) := by
  induction N with
  | zero => exact ⟨by simp [Fin.last], IntervalIntegrable.refl⟩
  | succ n ih =>
    obtain ⟨hsum, hint⟩ := ih (fun r ↦ x r.castSucc) (fun j ↦ hf j.castSucc)
    have hcast : ∀ j : Fin n, (j.castSucc).succ = (j.succ).castSucc := fun _ ↦ rfl
    refine ⟨?_, by simpa [Fin.succ_last] using hint.trans (hf (Fin.last n))⟩
    rw [Fin.sum_univ_castSucc]
    simp_rw [hcast, hsum]
    simpa [Fin.succ_last] using
      intervalIntegral.integral_add_adjacent_intervals hint (hf (Fin.last n))

private lemma sum_intervalIntegral_nodes {N : ℕ} (x : Fin (N + 1) → ℝ) {f : ℝ → ℝ}
    (hf : ∀ j : Fin N, IntervalIntegrable f volume (x j.castSucc) (x j.succ)) :
    (∑ j : Fin N, ∫ s in x j.castSucc..x j.succ, f s) = ∫ s in x 0..x (Fin.last N), f s :=
  (sum_intervalIntegral_nodes_aux x hf).1

/-! ### 1. One-dimensional computational mesh (`MeshPartition1D`) -/

/-- Strictly increasing partition $x_0 < x_1 < \dots < x_N$ of a compact 1D computational interval
into $N$ cells $I_j = [x_j, x_{j+1}]$. -/
@[ext]
structure MeshPartition1D (N : ℕ) where
  /-- Ordered mesh interface nodes $x_0, \dots, x_N$. -/
  node : Fin (N + 1) → ℝ
  /-- Strict monotonicity of the mesh nodes. -/
  strictMono_node : StrictMono node

namespace MeshPartition1D

section Basic

variable {N : ℕ} (M : MeshPartition1D N)

/-- Left endpoint $x_a = x_0$ of the computational domain. -/
def leftDomain : ℝ := M.node 0
theorem leftDomain_def : M.leftDomain = M.node 0 := rfl

/-- Right endpoint $x_b = x_N$ of the computational domain. -/
def rightDomain : ℝ := M.node (Fin.last N)
theorem rightDomain_def : M.rightDomain = M.node (Fin.last N) := rfl

/-- Total length $x_b - x_a$ of the computational domain. -/
def domainLength : ℝ := M.rightDomain - M.leftDomain
theorem domainLength_def : M.domainLength = M.rightDomain - M.leftDomain := rfl

/-- When $0 < N$, the computational domain has strictly positive length. -/
theorem domainLength_pos (hN : 0 < N) : 0 < M.domainLength :=
  sub_pos.mpr (M.strictMono_node (by simpa [Fin.lt_def] using hN))

/-- Left boundary $x_{j-1/2}$ of cell $j$. -/
def cellLeft (j : Fin N) : ℝ := M.node j.castSucc
theorem cellLeft_def (j : Fin N) : M.cellLeft j = M.node j.castSucc := rfl

/-- Right boundary $x_{j+1/2}$ of cell $j$. -/
def cellRight (j : Fin N) : ℝ := M.node j.succ
theorem cellRight_def (j : Fin N) : M.cellRight j = M.node j.succ := rfl

/-- Midpoint $x_j = \frac{1}{2}(x_{j-1/2} + x_{j+1/2})$ of cell $j$. -/
noncomputable def cellCenter (j : Fin N) : ℝ := (M.cellLeft j + M.cellRight j) / 2
theorem cellCenter_def (j : Fin N) : M.cellCenter j = (M.cellLeft j + M.cellRight j) / 2 := rfl

/-- Width $\Delta x_j = x_{j+1/2} - x_{j-1/2}$ of cell $j$. -/
def cellWidth (j : Fin N) : ℝ := M.cellRight j - M.cellLeft j
theorem cellWidth_def (j : Fin N) : M.cellWidth j = M.cellRight j - M.cellLeft j := rfl

/-- Closed interval $I_j = [x_{j-1/2}, x_{j+1/2}]$ of cell $j$. -/
def cellInterval (j : Fin N) : Set ℝ := Icc (M.cellLeft j) (M.cellRight j)
theorem cellInterval_def (j : Fin N) : M.cellInterval j = Icc (M.cellLeft j) (M.cellRight j) := rfl

@[simp, grind =] theorem mem_cellInterval_iff {j : Fin N} {x : ℝ} :
    x ∈ M.cellInterval j ↔ M.cellLeft j ≤ x ∧ x ≤ M.cellRight j := Iff.rfl

/-- Strict ordering $x_{j-1/2} < x_{j+1/2}$ on every cell $j$. -/
theorem cellLeft_lt_cellRight (j : Fin N) : M.cellLeft j < M.cellRight j :=
  M.strictMono_node j.castSucc_lt_succ

/-- Every cell has strictly positive width $\Delta x_j > 0$. -/
theorem cellWidth_pos (j : Fin N) : 0 < M.cellWidth j := sub_pos.mpr (M.cellLeft_lt_cellRight j)

/-- Consecutive cells share their common interface node when $j_1 + 1 = j_2$. -/
theorem cellRight_eq_cellLeft_succ {j₁ j₂ : Fin N} (h : j₁.val + 1 = j₂.val) :
    M.cellRight j₁ = M.cellLeft j₂ := by
  rw [cellRight_def, cellLeft_def]; congr 1; ext; simpa [Fin.val_succ, Fin.val_castSucc] using h

/-- The cell widths sum to the total domain length $x_b - x_a$. -/
@[simp, grind =] theorem sum_cellWidth : (∑ j : Fin N, M.cellWidth j) = M.domainLength := by
  simp only [cellWidth_def, Finset.sum_sub_distrib, cellRight_def, cellLeft_def,
    domainLength_def, rightDomain_def, leftDomain_def]
  linarith [Fin.sum_univ_succ M.node, Fin.sum_univ_castSucc M.node]

/-- Additivity of interval integrals across the mesh cells $I_j$. -/
theorem intervalIntegral_sum_cells {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume M.leftDomain M.rightDomain) :
    (∫ x in M.leftDomain..M.rightDomain, f x) =
      ∑ j : Fin N, ∫ x in M.cellLeft j..M.cellRight j, f x := by
  symm
  refine sum_intervalIntegral_nodes M.node fun j ↦ hf.mono_set ?_
  rw [← cellLeft_def, ← cellRight_def, uIcc_of_le (M.cellLeft_lt_cellRight j).le,
    leftDomain_def, rightDomain_def, uIcc_of_le (M.strictMono_node.monotone (Fin.zero_le _))]
  exact Icc_subset_Icc (M.strictMono_node.monotone (Fin.zero_le _))
    (M.strictMono_node.monotone (Fin.le_last _))

/-- Maximum cell width $\Delta x = \max_j \Delta x_j$ (equal to $0$ when $N = 0$). -/
def maxCellWidth : ℝ :=
  if hN : 0 < N then
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    Finset.univ.sup' Finset.univ_nonempty M.cellWidth
  else 0

theorem maxCellWidth_def : M.maxCellWidth =
    if hN : 0 < N then
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
      Finset.univ.sup' Finset.univ_nonempty M.cellWidth
    else 0 := rfl

/-- Every cell width is bounded above by `maxCellWidth`. -/
theorem cellWidth_le_maxCellWidth (j : Fin N) : M.cellWidth j ≤ M.maxCellWidth := by
  have hN : 0 < N := j.pos
  simp only [maxCellWidth_def, hN, ↓reduceDIte]
  exact Finset.le_sup' M.cellWidth (Finset.mem_univ j)

/-- When $0 < N$, the maximum cell width $\Delta x$ is strictly positive. -/
theorem maxCellWidth_pos (hN : 0 < N) : 0 < M.maxCellWidth :=
  (M.cellWidth_pos ⟨0, hN⟩).trans_le (M.cellWidth_le_maxCellWidth ⟨0, hN⟩)

end Basic

section Uniform

/-- Uniform mesh partitioning $[x_a, x_b]$ ($x_a < x_b$) into $N > 0$ cells of equal width
$(x_b - x_a) / N$. -/
noncomputable def uniform (xa xb : ℝ) (N : ℕ) (hab : xa < xb) (hN : 0 < N) :
    MeshPartition1D N where
  node r := xa + (r.val : ℝ) * ((xb - xa) / (N : ℝ))
  strictMono_node r₁ r₂ hr := by
    have hstep : 0 < (xb - xa) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
    have hlt : (r₁.val : ℝ) < (r₂.val : ℝ) := Nat.cast_lt.mpr hr
    nlinarith

@[simp, grind =] theorem uniform_node (xa xb : ℝ) (N : ℕ) (hab : xa < xb) (hN : 0 < N)
    (r : Fin (N + 1)) :
    (uniform xa xb N hab hN).node r = xa + (r.val : ℝ) * ((xb - xa) / (N : ℝ)) := rfl

@[simp, grind =] theorem uniform_leftDomain (xa xb : ℝ) (N : ℕ) (hab : xa < xb) (hN : 0 < N) :
    (uniform xa xb N hab hN).leftDomain = xa := by simp [leftDomain_def]

@[simp, grind =] theorem uniform_rightDomain (xa xb : ℝ) (N : ℕ) (hab : xa < xb) (hN : 0 < N) :
    (uniform xa xb N hab hN).rightDomain = xb := by
  rw [rightDomain_def, uniform_node, Fin.val_last,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]; ring

@[simp, grind =] theorem uniform_domainLength (xa xb : ℝ) (N : ℕ) (hab : xa < xb) (hN : 0 < N) :
    (uniform xa xb N hab hN).domainLength = xb - xa := by simp [domainLength_def]

@[simp, grind =] theorem uniform_cellLeft (xa xb : ℝ) (N : ℕ) (hab : xa < xb) (hN : 0 < N)
    (j : Fin N) :
    (uniform xa xb N hab hN).cellLeft j = xa + (j.val : ℝ) * ((xb - xa) / (N : ℝ)) := by
  simp [cellLeft_def, Fin.val_castSucc]

@[simp, grind =] theorem uniform_cellRight (xa xb : ℝ) (N : ℕ) (hab : xa < xb) (hN : 0 < N)
    (j : Fin N) :
    (uniform xa xb N hab hN).cellRight j = xa + ((j.val : ℝ) + 1) * ((xb - xa) / (N : ℝ)) := by
  simp [cellRight_def, Fin.val_succ, Nat.cast_add]

@[simp, grind =] theorem uniform_cellWidth (xa xb : ℝ) (N : ℕ) (hab : xa < xb) (hN : 0 < N)
    (j : Fin N) : (uniform xa xb N hab hN).cellWidth j = (xb - xa) / (N : ℝ) := by
  rw [cellWidth_def, uniform_cellRight, uniform_cellLeft]; ring

@[simp, grind =] theorem uniform_maxCellWidth (xa xb : ℝ) (N : ℕ) (hab : xa < xb) (hN : 0 < N) :
    (uniform xa xb N hab hN).maxCellWidth = (xb - xa) / (N : ℝ) := by
  simp only [maxCellWidth_def, hN, ↓reduceDIte]
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) ?_
  have hle := Finset.le_sup' (uniform xa xb N hab hN).cellWidth (Finset.mem_univ ⟨0, hN⟩)
  rwa [uniform_cellWidth] at hle

end Uniform

end MeshPartition1D

/-! ### 2. Dynamic space-time partition (`DynamicMesh1D`) -/

/-- One-step space-time dynamic mesh over $[t_{\mathrm{Start}}, t_{\mathrm{End}}]$ whose moving
interfaces $\tilde{x}_r(t) = x_r + (t - t_{\mathrm{End}})\,\nu_r$ emanate backward in time from a
target Eulerian mesh at $t_{\mathrm{End}}$ with interface velocities $\nu_r$. -/
@[ext]
structure DynamicMesh1D (N : ℕ) where
  /-- Target background Eulerian mesh at $t_{\mathrm{End}}$. -/
  mesh : MeshPartition1D N
  /-- Initial time $t^n$ of the step. -/
  tStart : ℝ
  /-- Final time $t^{n+1}$ of the step. -/
  tEnd : ℝ
  /-- Strict positivity of the time step $t^n < t^{n+1}$. -/
  ht : tStart < tEnd
  /-- Approximate characteristic velocities $\nu_{j-1/2}$ assigned to the mesh nodes. -/
  interfaceVel : Fin (N + 1) → ℝ

namespace DynamicMesh1D

section Geometry

variable {N : ℕ} (D : DynamicMesh1D N)

/-- Time-step size $\Delta t = t_{\mathrm{End}} - t_{\mathrm{Start}}$. -/
def dt : ℝ := D.tEnd - D.tStart
theorem dt_def : D.dt = D.tEnd - D.tStart := rfl

/-- Strict positivity $\Delta t > 0$ of the time step. -/
theorem dt_pos : 0 < D.dt := sub_pos.mpr D.ht

/-- Dynamic node trajectory $\tilde{x}_r(t) = x_r + (t - t_{\mathrm{End}})\,\nu_r$. -/
def dynNode (r : Fin (N + 1)) (t : ℝ) : ℝ := D.mesh.node r + (t - D.tEnd) * D.interfaceVel r
theorem dynNode_def (r : Fin (N + 1)) (t : ℝ) :
    D.dynNode r t = D.mesh.node r + (t - D.tEnd) * D.interfaceVel r := rfl

/-- Dynamic left cell boundary $\tilde{x}_{j-1/2}(t)$. -/
def dynLeft (j : Fin N) (t : ℝ) : ℝ := D.dynNode j.castSucc t
theorem dynLeft_def (j : Fin N) (t : ℝ) : D.dynLeft j t = D.dynNode j.castSucc t := rfl

/-- Dynamic right cell boundary $\tilde{x}_{j+1/2}(t)$. -/
def dynRight (j : Fin N) (t : ℝ) : ℝ := D.dynNode j.succ t
theorem dynRight_def (j : Fin N) (t : ℝ) : D.dynRight j t = D.dynNode j.succ t := rfl

/-- Dynamic cell width $\Delta x_j(t) = \tilde{x}_{j+1/2}(t) - \tilde{x}_{j-1/2}(t)$. -/
def dynCellWidth (j : Fin N) (t : ℝ) : ℝ := D.dynRight j t - D.dynLeft j t
theorem dynCellWidth_def (j : Fin N) (t : ℝ) :
    D.dynCellWidth j t = D.dynRight j t - D.dynLeft j t := rfl

@[simp, grind =] theorem dynNode_tEnd (r : Fin (N + 1)) : D.dynNode r D.tEnd = D.mesh.node r := by
  simp [dynNode_def]

@[simp, grind =] theorem dynLeft_tEnd (j : Fin N) : D.dynLeft j D.tEnd = D.mesh.cellLeft j := by
  simp [dynLeft_def, MeshPartition1D.cellLeft_def]

@[simp, grind =] theorem dynRight_tEnd (j : Fin N) : D.dynRight j D.tEnd = D.mesh.cellRight j := by
  simp [dynRight_def, MeshPartition1D.cellRight_def]

@[simp, grind =] theorem dynCellWidth_tEnd (j : Fin N) :
    D.dynCellWidth j D.tEnd = D.mesh.cellWidth j := by
  simp [dynCellWidth_def, MeshPartition1D.cellWidth_def]

/-- Each dynamic node $\tilde{x}_r(t)$ moves with constant velocity $\nu_r$. -/
theorem hasDerivAt_dynNode (r : Fin (N + 1)) (t : ℝ) :
    HasDerivAt (D.dynNode r) (D.interfaceVel r) t := by
  unfold dynNode
  simpa using (((hasDerivAt_id t).sub_const D.tEnd).mul_const (D.interfaceVel r)).const_add
    (D.mesh.node r)

/-- Explicit affine formula for the dynamic cell width $\Delta x_j(t)$. -/
theorem dynCellWidth_eq (j : Fin N) (t : ℝ) :
    D.dynCellWidth j t =
      D.mesh.cellWidth j + (D.interfaceVel j.castSucc - D.interfaceVel j.succ) * (D.tEnd - t) := by
  simp only [dynCellWidth_def, dynRight_def, dynLeft_def, dynNode_def,
    MeshPartition1D.cellWidth_def, MeshPartition1D.cellRight_def, MeshPartition1D.cellLeft_def]
  ring

/-- Upstream node $x_r^\star = \tilde{x}_r(t_{\mathrm{Start}})$ at the initial time level. -/
def upstreamNode (r : Fin (N + 1)) : ℝ := D.dynNode r D.tStart
theorem upstreamNode_def (r : Fin (N + 1)) : D.upstreamNode r = D.dynNode r D.tStart := rfl

/-- Left endpoint $x_{j-1/2}^\star$ of the upstream cell $I_j^\star$. -/
def upstreamLeft (j : Fin N) : ℝ := D.dynLeft j D.tStart
theorem upstreamLeft_def (j : Fin N) : D.upstreamLeft j = D.dynLeft j D.tStart := rfl

/-- Right endpoint $x_{j+1/2}^\star$ of the upstream cell $I_j^\star$. -/
def upstreamRight (j : Fin N) : ℝ := D.dynRight j D.tStart
theorem upstreamRight_def (j : Fin N) : D.upstreamRight j = D.dynRight j D.tStart := rfl

/-- Width $\Delta x_j^\star = x_{j+1/2}^\star - x_{j-1/2}^\star$ of the upstream cell. -/
def upstreamCellWidth (j : Fin N) : ℝ := D.dynCellWidth j D.tStart
theorem upstreamCellWidth_def (j : Fin N) : D.upstreamCellWidth j = D.dynCellWidth j D.tStart :=
  rfl

/-- Explicit displacement formula $x_{j-1/2}^\star = x_{j-1/2} - \Delta t\,\nu_{j-1/2}$. -/
theorem upstreamLeft_eq (j : Fin N) :
    D.upstreamLeft j = D.mesh.cellLeft j - D.dt * D.interfaceVel j.castSucc := by
  simp only [upstreamLeft_def, dynLeft_def, dynNode_def, MeshPartition1D.cellLeft_def, dt_def]; ring

/-- Explicit displacement formula $x_{j+1/2}^\star = x_{j+1/2} - \Delta t\,\nu_{j+1/2}$. -/
theorem upstreamRight_eq (j : Fin N) :
    D.upstreamRight j = D.mesh.cellRight j - D.dt * D.interfaceVel j.succ := by
  simp only [upstreamRight_def, dynRight_def, dynNode_def, MeshPartition1D.cellRight_def, dt_def]
  ring

/-- Explicit width formula
$\Delta x_j^\star = \Delta x_j + (\nu_{j-1/2} - \nu_{j+1/2})\,\Delta t$. -/
theorem upstreamCellWidth_eq (j : Fin N) :
    D.upstreamCellWidth j =
      D.mesh.cellWidth j + (D.interfaceVel j.castSucc - D.interfaceVel j.succ) * D.dt := by
  rw [upstreamCellWidth_def, dynCellWidth_eq, dt_def]

/-- Convex-combination non-crossing guarantee: if $\Delta x_j^\star > 0$, then
$\Delta x_j(t) > 0$ for every $t \in [t_{\mathrm{Start}}, t_{\mathrm{End}}]$. -/
theorem dynCellWidth_pos_of_upstream_pos {j : Fin N} (hup : 0 < D.upstreamCellWidth j)
    {t : ℝ} (ht : t ∈ Icc D.tStart D.tEnd) : 0 < D.dynCellWidth j t := by
  have hconv : (D.tEnd - D.tStart) * D.dynCellWidth j t =
      (D.tEnd - t) * D.upstreamCellWidth j + (t - D.tStart) * D.mesh.cellWidth j := by
    rw [dynCellWidth_eq, upstreamCellWidth_eq, dt_def]; ring
  exact (lt_min hup (D.mesh.cellWidth_pos j)).trans_le
    (affine_mem_Icc_of_endpoints D.ht ht hconv).1

end Geometry

section Periodic

variable {N : ℕ} (D : DynamicMesh1D N)

/-- Periodic interface velocity condition $\nu_0 = \nu_N$ matching the domain endpoints. -/
def IsPeriodicVel : Prop := D.interfaceVel 0 = D.interfaceVel (Fin.last N)

@[simp, grind =] theorem isPeriodicVel_iff :
    D.IsPeriodicVel ↔ D.interfaceVel 0 = D.interfaceVel (Fin.last N) := Iff.rfl

/-- Under periodic endpoint velocities, the dynamic span equals $x_b - x_a$ at every time $t$. -/
theorem dynNode_last_sub_zero (hper : D.IsPeriodicVel) (t : ℝ) :
    D.dynNode (Fin.last N) t - D.dynNode 0 t = D.mesh.domainLength := by
  rw [isPeriodicVel_iff] at hper
  simp only [dynNode_def, MeshPartition1D.domainLength_def, MeshPartition1D.rightDomain_def,
    MeshPartition1D.leftDomain_def, ← hper]; ring

/-- Under periodic endpoint velocities, the upstream mesh spans $x_b - x_a$. -/
theorem upstreamNode_last_sub_zero (hper : D.IsPeriodicVel) :
    D.upstreamNode (Fin.last N) - D.upstreamNode 0 = D.mesh.domainLength :=
  D.dynNode_last_sub_zero hper D.tStart

/-- Unconditional upstream periodic integral conservation: for any locally integrable periodic
function $f$ of period $x_b - x_a$, the sum of integrals over the upstream cells $I_j^\star$
equals the sum of integrals over the Eulerian cells $I_j$, regardless of CFL number. -/
theorem sum_upstream_intervalIntegral_periodic {f : ℝ → ℝ} (hper : D.IsPeriodicVel)
    (hf_per : Function.Periodic f D.mesh.domainLength)
    (hf_int : ∀ a b, IntervalIntegrable f volume a b) :
    (∑ j : Fin N, ∫ x in D.upstreamLeft j..D.upstreamRight j, f x) =
      ∑ j : Fin N, ∫ x in D.mesh.cellLeft j..D.mesh.cellRight j, f x := by
  simp only [upstreamLeft_def, dynLeft_def, upstreamRight_def, dynRight_def]
  rw [sum_intervalIntegral_nodes (fun r ↦ D.dynNode r D.tStart) (fun _ ↦ hf_int _ _),
    ← D.mesh.intervalIntegral_sum_cells (hf_int _ _)]
  have hspan : D.dynNode (Fin.last N) D.tStart =
      D.dynNode 0 D.tStart + D.mesh.domainLength := by
    linarith [D.dynNode_last_sub_zero hper D.tStart]
  have hdom : D.mesh.rightDomain = D.mesh.leftDomain + D.mesh.domainLength := by
    simp [MeshPartition1D.domainLength_def]
  rw [hspan, hdom]
  exact hf_per.intervalIntegral_add_eq (D.dynNode 0 D.tStart) D.mesh.leftDomain

end Periodic

section ReferenceMap

variable {N : ℕ} (D : DynamicMesh1D N)

/-- Affine reference-to-dynamic coordinate map $\tilde{x}(t; (\xi, t_{\mathrm{End}}))$. -/
noncomputable def refToDyn (j : Fin N) (t ξ : ℝ) : ℝ :=
  D.dynLeft j t + (D.dynCellWidth j t / D.mesh.cellWidth j) * (ξ - D.mesh.cellLeft j)

theorem refToDyn_def (j : Fin N) (t ξ : ℝ) : D.refToDyn j t ξ =
    D.dynLeft j t + (D.dynCellWidth j t / D.mesh.cellWidth j) * (ξ - D.mesh.cellLeft j) := rfl

/-- Inverse dynamic-to-reference affine coordinate map sending $x \in \tilde{I}_j(t)$ to $I_j$. -/
noncomputable def dynToRef (j : Fin N) (t x : ℝ) : ℝ :=
  D.mesh.cellLeft j + (D.mesh.cellWidth j / D.dynCellWidth j t) * (x - D.dynLeft j t)

theorem dynToRef_def (j : Fin N) (t x : ℝ) : D.dynToRef j t x =
    D.mesh.cellLeft j + (D.mesh.cellWidth j / D.dynCellWidth j t) * (x - D.dynLeft j t) := rfl

@[simp, grind =] theorem refToDyn_cellLeft (j : Fin N) (t : ℝ) :
    D.refToDyn j t (D.mesh.cellLeft j) = D.dynLeft j t := by simp [refToDyn_def]

@[simp, grind =] theorem refToDyn_cellRight (j : Fin N) (t : ℝ) :
    D.refToDyn j t (D.mesh.cellRight j) = D.dynRight j t := by
  rw [refToDyn_def, ← MeshPartition1D.cellWidth_def,
    div_mul_cancel₀ _ (D.mesh.cellWidth_pos j).ne', dynCellWidth_def]; ring

@[simp, grind =] theorem dynToRef_dynLeft (j : Fin N) (t : ℝ) :
    D.dynToRef j t (D.dynLeft j t) = D.mesh.cellLeft j := by simp [dynToRef_def]

/-- Right-endpoint evaluation of `dynToRef` when $\Delta x_j(t) \ne 0$. -/
theorem dynToRef_dynRight {j : Fin N} {t : ℝ} (hw : D.dynCellWidth j t ≠ 0) :
    D.dynToRef j t (D.dynRight j t) = D.mesh.cellRight j := by
  rw [dynToRef_def, ← dynCellWidth_def, div_mul_cancel₀ _ hw, MeshPartition1D.cellWidth_def]; ring

@[simp, grind =] theorem refToDyn_tEnd (j : Fin N) (ξ : ℝ) : D.refToDyn j D.tEnd ξ = ξ := by
  rw [refToDyn_def, dynLeft_tEnd, dynCellWidth_tEnd, div_self (D.mesh.cellWidth_pos j).ne']; ring

@[simp, grind =] theorem dynToRef_tEnd (j : Fin N) (x : ℝ) : D.dynToRef j D.tEnd x = x := by
  rw [dynToRef_def, dynLeft_tEnd, dynCellWidth_tEnd, div_self (D.mesh.cellWidth_pos j).ne']; ring

/-- In the Eulerian zero-velocity limit $\nu \equiv 0$, `refToDyn` is the identity at all times. -/
theorem refToDyn_of_interfaceVel_zero (h0 : D.interfaceVel = 0) (j : Fin N) (t ξ : ℝ) :
    D.refToDyn j t ξ = ξ := by
  have hL : D.dynLeft j t = D.mesh.cellLeft j := by
    simp [dynLeft_def, dynNode_def, h0, MeshPartition1D.cellLeft_def]
  have hW : D.dynCellWidth j t = D.mesh.cellWidth j := by simp [dynCellWidth_eq, h0]
  rw [refToDyn_def, hL, hW, div_self (D.mesh.cellWidth_pos j).ne']; ring

/-- In the Eulerian zero-velocity limit $\nu \equiv 0$, `dynToRef` is the identity at all times. -/
theorem dynToRef_of_interfaceVel_zero (h0 : D.interfaceVel = 0) (j : Fin N) (t x : ℝ) :
    D.dynToRef j t x = x := by
  have hL : D.dynLeft j t = D.mesh.cellLeft j := by
    simp [dynLeft_def, dynNode_def, h0, MeshPartition1D.cellLeft_def]
  have hW : D.dynCellWidth j t = D.mesh.cellWidth j := by simp [dynCellWidth_eq, h0]
  rw [dynToRef_def, hL, hW, div_self (D.mesh.cellWidth_pos j).ne']; ring

/-- `refToDyn` is right-inverse to `dynToRef` whenever $\Delta x_j(t) \ne 0$. -/
theorem refToDyn_dynToRef {j : Fin N} {t : ℝ} (hw : D.dynCellWidth j t ≠ 0) (x : ℝ) :
    D.refToDyn j t (D.dynToRef j t x) = x := by
  have hm : D.mesh.cellWidth j ≠ 0 := (D.mesh.cellWidth_pos j).ne'
  rw [refToDyn_def, dynToRef_def]; field_simp [hw, hm]; ring

/-- `dynToRef` is left-inverse to `refToDyn` whenever $\Delta x_j(t) \ne 0$. -/
theorem dynToRef_refToDyn {j : Fin N} {t : ℝ} (hw : D.dynCellWidth j t ≠ 0) (ξ : ℝ) :
    D.dynToRef j t (D.refToDyn j t ξ) = ξ := by
  have hm : D.mesh.cellWidth j ≠ 0 := (D.mesh.cellWidth_pos j).ne'
  rw [dynToRef_def, refToDyn_def]; field_simp [hw, hm]; ring

/-- Spatial Jacobian $\frac{\partial \tilde{x}}{\partial \xi} = \frac{\Delta x_j(t)}{\Delta x_j}$
of `refToDyn`. -/
theorem hasDerivAt_refToDyn_xi (j : Fin N) (t ξ : ℝ) :
    HasDerivAt (D.refToDyn j t) (D.dynCellWidth j t / D.mesh.cellWidth j) ξ := by
  unfold refToDyn
  simpa using (((hasDerivAt_id ξ).sub_const (D.mesh.cellLeft j)).const_mul
    (D.dynCellWidth j t / D.mesh.cellWidth j)).const_add (D.dynLeft j t)

/-- Affine change-of-variables pulling an interval integral over $\tilde{I}_j(t)$ back to $I_j$. -/
theorem intervalIntegral_dyn_eq_ref (j : Fin N) (t : ℝ) (g : ℝ → ℝ) :
    (∫ x in D.dynLeft j t..D.dynRight j t, g x) =
      ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        g (D.refToDyn j t ξ) * (D.dynCellWidth j t / D.mesh.cellWidth j) := by
  set c : ℝ := D.dynCellWidth j t / D.mesh.cellWidth j
  set d : ℝ := D.dynLeft j t - c * D.mesh.cellLeft j
  have href : ∀ ξ : ℝ, D.refToDyn j t ξ = d + c * ξ := fun ξ ↦ by
    simp only [refToDyn_def, c, d]; ring
  have ha : d + c * D.mesh.cellLeft j = D.dynLeft j t := by rw [← href, refToDyn_cellLeft]
  have hb : d + c * D.mesh.cellRight j = D.dynRight j t := by rw [← href, refToDyn_cellRight]
  simp_rw [href, mul_comm (g _) c, intervalIntegral.integral_const_mul]
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul, ha, hb]

/-- Affine Eulerian-Lagrangian adjoint velocity field $\alpha(x, t)$ on $\tilde{I}_j(t)$. -/
noncomputable def eldgAdjointVel (j : Fin N) (t x : ℝ) : ℝ :=
  -D.interfaceVel j.castSucc * ((x - D.dynRight j t) / D.dynCellWidth j t) +
    D.interfaceVel j.succ * ((x - D.dynLeft j t) / D.dynCellWidth j t)

theorem eldgAdjointVel_def (j : Fin N) (t x : ℝ) : D.eldgAdjointVel j t x =
    -D.interfaceVel j.castSucc * ((x - D.dynRight j t) / D.dynCellWidth j t) +
      D.interfaceVel j.succ * ((x - D.dynLeft j t) / D.dynCellWidth j t) := rfl

/-- At the left moving interface $\tilde{x}_{j-1/2}(t)$, `eldgAdjointVel` equals $\nu_{j-1/2}$. -/
theorem eldgAdjointVel_dynLeft {j : Fin N} {t : ℝ} (hw : D.dynCellWidth j t ≠ 0) :
    D.eldgAdjointVel j t (D.dynLeft j t) = D.interfaceVel j.castSucc := by
  have hsub : D.dynLeft j t - D.dynRight j t = -D.dynCellWidth j t := by rw [dynCellWidth_def]; ring
  rw [eldgAdjointVel_def, sub_self, zero_div, mul_zero, add_zero, hsub, neg_div, div_self hw]; ring

/-- At the right moving interface $\tilde{x}_{j+1/2}(t)$, `eldgAdjointVel` equals $\nu_{j+1/2}$. -/
theorem eldgAdjointVel_dynRight {j : Fin N} {t : ℝ} (hw : D.dynCellWidth j t ≠ 0) :
    D.eldgAdjointVel j t (D.dynRight j t) = D.interfaceVel j.succ := by
  rw [eldgAdjointVel_def, sub_self, zero_div, mul_zero, zero_add, ← dynCellWidth_def, div_self hw,
    mul_one]

/-- Spatial derivative $\partial_x \alpha(x, t) = \frac{\nu_{j+1/2} - \nu_{j-1/2}}{\Delta x_j(t)}$
of `eldgAdjointVel`. -/
theorem hasDerivAt_eldgAdjointVel_x (j : Fin N) (t x : ℝ) :
    HasDerivAt (D.eldgAdjointVel j t)
      ((D.interfaceVel j.succ - D.interfaceVel j.castSucc) / D.dynCellWidth j t) x := by
  unfold eldgAdjointVel
  exact (((((hasDerivAt_id x).sub_const (D.dynRight j t)).div_const
      (D.dynCellWidth j t)).const_mul (-D.interfaceVel j.castSucc)).add
    ((((hasDerivAt_id x).sub_const (D.dynLeft j t)).div_const
      (D.dynCellWidth j t)).const_mul (D.interfaceVel j.succ))).congr_deriv (by ring)

/-- Material-velocity identity: $\tau \mapsto \tilde{x}(\tau; (\xi, t_{\mathrm{End}}))$ has time
derivative $\alpha(\tilde{x}(t; (\xi, t_{\mathrm{End}})), t)$ whenever $\Delta x_j(t) \ne 0$. -/
theorem hasDerivAt_refToDyn_t {j : Fin N} {t : ℝ} (hw : D.dynCellWidth j t ≠ 0) (ξ : ℝ) :
    HasDerivAt (fun τ ↦ D.refToDyn j τ ξ) (D.eldgAdjointVel j t (D.refToDyn j t ξ)) t := by
  have hm : D.mesh.cellWidth j ≠ 0 := (D.mesh.cellWidth_pos j).ne'
  have hd : HasDerivAt (fun τ ↦ D.refToDyn j τ ξ)
      (D.interfaceVel j.castSucc +
        ((D.interfaceVel j.succ - D.interfaceVel j.castSucc) / D.mesh.cellWidth j) *
          (ξ - D.mesh.cellLeft j)) t := by
    unfold refToDyn dynCellWidth dynRight dynLeft
    exact (D.hasDerivAt_dynNode j.castSucc t).add
      (((((D.hasDerivAt_dynNode j.succ t).sub (D.hasDerivAt_dynNode j.castSucc t)).div_const
        (D.mesh.cellWidth j)).mul_const (ξ - D.mesh.cellLeft j)))
  refine hd.congr_deriv ?_
  have hsubR : D.refToDyn j t ξ - D.dynRight j t =
      D.dynCellWidth j t * ((ξ - D.mesh.cellLeft j) / D.mesh.cellWidth j - 1) := by
    rw [refToDyn_def, dynCellWidth_def]; field_simp [hm]; ring
  have hsubL : D.refToDyn j t ξ - D.dynLeft j t =
      D.dynCellWidth j t * ((ξ - D.mesh.cellLeft j) / D.mesh.cellWidth j) := by
    rw [refToDyn_def]; ring
  rw [eldgAdjointVel_def, hsubR, hsubL, mul_div_cancel_left₀ _ hw, mul_div_cancel_left₀ _ hw]; ring

end ReferenceMap

/-! ### 3. Extended adjoint interval $I_j^{**}$, frozen-velocity adjoint, and hyperbolic systems -/

section ExtendedAdjoint

variable {N : ℕ} (D : DynamicMesh1D N)

/-- Left endpoint $x_{j-1/2}^{**} = \min(x_{j-1/2},\, x_{j-1/2}^\star + \alpha_j \Delta t)$. -/
def adjointExtLeft (j : Fin N) (αj : ℝ) : ℝ :=
  min (D.mesh.cellLeft j) (D.upstreamLeft j + αj * D.dt)

theorem adjointExtLeft_def (j : Fin N) (αj : ℝ) :
    D.adjointExtLeft j αj = min (D.mesh.cellLeft j) (D.upstreamLeft j + αj * D.dt) := rfl

/-- Right endpoint $x_{j+1/2}^{**} = \max(x_{j+1/2},\, x_{j+1/2}^\star + \alpha_j \Delta t)$. -/
def adjointExtRight (j : Fin N) (αj : ℝ) : ℝ :=
  max (D.mesh.cellRight j) (D.upstreamRight j + αj * D.dt)

theorem adjointExtRight_def (j : Fin N) (αj : ℝ) :
    D.adjointExtRight j αj = max (D.mesh.cellRight j) (D.upstreamRight j + αj * D.dt) := rfl

/-- Extended interval $I_j^{**} = [x_{j-1/2}^{**}, x_{j+1/2}^{**}]$ supporting terminal test data
$\Psi$. -/
def adjointExtInterval (j : Fin N) (αj : ℝ) : Set ℝ :=
  Icc (D.adjointExtLeft j αj) (D.adjointExtRight j αj)

theorem adjointExtInterval_def (j : Fin N) (αj : ℝ) :
    D.adjointExtInterval j αj = Icc (D.adjointExtLeft j αj) (D.adjointExtRight j αj) := rfl

/-- The Eulerian cell $I_j$ is contained in $I_j^{**}$. -/
theorem cellInterval_subset_adjointExt (j : Fin N) (αj : ℝ) :
    D.mesh.cellInterval j ⊆ D.adjointExtInterval j αj :=
  Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)

/-- Exact characteristic-foot containment: for every $t \in [t_{\mathrm{Start}}, t_{\mathrm{End}}]$
and $x \in \tilde{I}_j(t)$, $x - \alpha_j (t - t_{\mathrm{End}}) \in I_j^{**}$. -/
theorem characteristicFoot_mem_adjointExt {j : Fin N} {αj t x : ℝ}
    (ht : t ∈ Icc D.tStart D.tEnd) (hx : x ∈ Icc (D.dynLeft j t) (D.dynRight j t)) :
    x - αj * (t - D.tEnd) ∈ Icc (D.adjointExtLeft j αj) (D.adjointExtRight j αj) := by
  have hL : (D.tEnd - D.tStart) * (D.dynLeft j t - αj * (t - D.tEnd)) =
      (D.tEnd - t) * (D.upstreamLeft j + αj * D.dt) + (t - D.tStart) * D.mesh.cellLeft j := by
    rw [dynLeft_def, dynNode_def, upstreamLeft_eq, MeshPartition1D.cellLeft_def, dt_def]; ring
  have hR : (D.tEnd - D.tStart) * (D.dynRight j t - αj * (t - D.tEnd)) =
      (D.tEnd - t) * (D.upstreamRight j + αj * D.dt) + (t - D.tStart) * D.mesh.cellRight j := by
    rw [dynRight_def, dynNode_def, upstreamRight_eq, MeshPartition1D.cellRight_def, dt_def]; ring
  have hbL := (affine_mem_Icc_of_endpoints D.ht ht hL).1
  have hbR := (affine_mem_Icc_of_endpoints D.ht ht hR).2
  rw [min_comm] at hbL; rw [max_comm] at hbR
  exact ⟨by linarith [hx.1, adjointExtLeft_def D j αj],
    by linarith [hx.2, adjointExtRight_def D j αj]⟩

end ExtendedAdjoint

end DynamicMesh1D

/-- Exact solution $\psi(x, t) = \Psi(x - \alpha_j (t - t_{\mathrm{End}}))$ of the frozen-velocity
local terminal-value adjoint equation $\psi_t + \alpha_j \psi_x = 0$. -/
def geldgAdjointSol (Ψ : ℝ → ℝ) (tEnd αj x t : ℝ) : ℝ := Ψ (x - αj * (t - tEnd))
theorem geldgAdjointSol_def (Ψ : ℝ → ℝ) (tEnd αj : ℝ) :
    geldgAdjointSol Ψ tEnd αj = fun x t ↦ Ψ (x - αj * (t - tEnd)) := rfl

@[grind =] theorem geldgAdjointSol_apply (Ψ : ℝ → ℝ) (tEnd αj x t : ℝ) :
    geldgAdjointSol Ψ tEnd αj x t = Ψ (x - αj * (t - tEnd)) := rfl

@[simp, grind =] theorem geldgAdjointSol_tEnd (Ψ : ℝ → ℝ) (tEnd αj x : ℝ) :
    geldgAdjointSol Ψ tEnd αj x tEnd = Ψ x := by simp [geldgAdjointSol_apply]

/-- Spatial derivative $\partial_x \psi(x, t) = \Psi'(x - \alpha_j(t - t_{\mathrm{End}}))$ of
`geldgAdjointSol`. -/
theorem hasDerivAt_geldgAdjointSol_x {Ψ : ℝ → ℝ} {tEnd αj x t dΨ : ℝ}
    (hΨ : HasDerivAt Ψ dΨ (x - αj * (t - tEnd))) :
    HasDerivAt (fun y ↦ geldgAdjointSol Ψ tEnd αj y t) dΨ x := by
  unfold geldgAdjointSol
  exact (hΨ.comp x ((hasDerivAt_id x).sub_const (αj * (t - tEnd)))).congr_deriv (mul_one dΨ)

/-- Time derivative $\partial_t \psi(x, t) = -\alpha_j \Psi'(x - \alpha_j(t - t_{\mathrm{End}}))$
of `geldgAdjointSol`. -/
theorem hasDerivAt_geldgAdjointSol_t {Ψ : ℝ → ℝ} {tEnd αj x t dΨ : ℝ}
    (hΨ : HasDerivAt Ψ dΨ (x - αj * (t - tEnd))) :
    HasDerivAt (fun τ ↦ geldgAdjointSol Ψ tEnd αj x τ) (-αj * dΨ) t := by
  unfold geldgAdjointSol
  have hinner : HasDerivAt (fun τ ↦ x - αj * (τ - tEnd)) (-αj) t := by
    simpa using (((hasDerivAt_id t).sub_const tEnd).const_mul αj).const_sub x
  exact (hΨ.comp t hinner).congr_deriv (by ring)

/-- `geldgAdjointSol` satisfies $\partial_t \psi + \alpha_j \partial_x \psi = 0$. -/
theorem geldgAdjointSol_pde {Ψ : ℝ → ℝ} {tEnd αj x t dΨ : ℝ}
    (hΨ : HasDerivAt Ψ dΨ (x - αj * (t - tEnd))) :
    HasDerivAt (fun τ ↦ geldgAdjointSol Ψ tEnd αj x τ) (-αj * dΨ) t ∧
      HasDerivAt (fun y ↦ geldgAdjointSol Ψ tEnd αj y t) dΨ x ∧ (-αj * dΨ) + αj * dΨ = 0 :=
  ⟨hasDerivAt_geldgAdjointSol_t hΨ, hasDerivAt_geldgAdjointSol_x hΨ, by ring⟩

/-- `deriv` form of $\partial_t \psi + \alpha_j \partial_x \psi = 0$ for `geldgAdjointSol`. -/
theorem deriv_geldgAdjointSol_pde {Ψ : ℝ → ℝ} {tEnd αj x t : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (x - αj * (t - tEnd))) :
    deriv (fun τ ↦ geldgAdjointSol Ψ tEnd αj x τ) t +
      αj * deriv (fun y ↦ geldgAdjointSol Ψ tEnd αj y t) x = 0 := by
  rw [(hasDerivAt_geldgAdjointSol_t hΨ.hasDerivAt).deriv,
    (hasDerivAt_geldgAdjointSol_x hΨ.hasDerivAt).deriv]; ring

private lemma hasDerivAt_dotProduct {m : ℕ} {f g : ℝ → Fin m → ℝ} {f' g' : Fin m → ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (f' ⬝ᵥ g s + f s ⬝ᵥ g') s := by
  have hfi : ∀ i : Fin m, HasDerivAt (fun τ ↦ f τ i) (f' i) s := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s hf
  have hgi : ∀ i : Fin m, HasDerivAt (fun τ ↦ g τ i) (g' i) s := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt s hg
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    ((hfi i).mul (hgi i)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  simpa [dotProduct, Finset.sum_add_distrib] using hsum

/-- 1D linear hyperbolic system frozen-matrix adjoint identity: if $U$ solves
$\partial_t U + \partial_x(A(x) U) = 0$ and $\Phi$ solves $\partial_t \Phi + A_j^{\mathsf{T}}
\partial_x \Phi = 0$, then $\partial_t(\Phi \cdot U) + \partial_x(\Phi \cdot (A(x) U)) =
(\partial_x \Phi) \cdot ((A(x) - A_j) U)$. -/
theorem hyperbolic_system_frozen_adjoint_identity {m : ℕ}
    {U Φ : ℝ → ℝ → Fin m → ℝ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {Aj : Matrix (Fin m) (Fin m) ℝ} {Ut AUx Φt Φx : Fin m → ℝ} {x t : ℝ}
    (hUt : HasDerivAt (fun τ ↦ U x τ) Ut t) (hAUx : HasDerivAt (fun y ↦ A y *ᵥ U y t) AUx x)
    (hΦt : HasDerivAt (fun τ ↦ Φ x τ) Φt t) (hΦx : HasDerivAt (fun y ↦ Φ y t) Φx x)
    (hU_pde : Ut + AUx = 0) (hΦ_pde : Φt + Aj.transpose *ᵥ Φx = 0) :
    HasDerivAt (fun τ ↦ Φ x τ ⬝ᵥ U x τ) (Φt ⬝ᵥ U x t + Φ x t ⬝ᵥ Ut) t ∧
      HasDerivAt (fun y ↦ Φ y t ⬝ᵥ (A y *ᵥ U y t)) (Φx ⬝ᵥ (A x *ᵥ U x t) + Φ x t ⬝ᵥ AUx) x ∧
      (Φt ⬝ᵥ U x t + Φ x t ⬝ᵥ Ut) + (Φx ⬝ᵥ (A x *ᵥ U x t) + Φ x t ⬝ᵥ AUx) =
        Φx ⬝ᵥ ((A x - Aj) *ᵥ U x t) := by
  refine ⟨hasDerivAt_dotProduct hΦt hUt, hasDerivAt_dotProduct hΦx hAUx, ?_⟩
  have hadj : (Aj.transpose *ᵥ Φx) ⬝ᵥ U x t = Φx ⬝ᵥ (Aj *ᵥ U x t) := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  rw [eq_neg_of_add_eq_zero_left hU_pde, eq_neg_of_add_eq_zero_left hΦ_pde,
    dotProduct_neg, neg_dotProduct, hadj, Matrix.sub_mulVec, dotProduct_sub]; ring

/-- `deriv` form of the 1D linear hyperbolic system frozen-matrix adjoint identity. -/
theorem deriv_hyperbolic_system_frozen_adjoint {m : ℕ}
    {U Φ : ℝ → ℝ → Fin m → ℝ} {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {Aj : Matrix (Fin m) (Fin m) ℝ} {Ut AUx Φt Φx : Fin m → ℝ} {x t : ℝ}
    (hUt : HasDerivAt (fun τ ↦ U x τ) Ut t) (hAUx : HasDerivAt (fun y ↦ A y *ᵥ U y t) AUx x)
    (hΦt : HasDerivAt (fun τ ↦ Φ x τ) Φt t) (hΦx : HasDerivAt (fun y ↦ Φ y t) Φx x)
    (hU_pde : Ut + AUx = 0) (hΦ_pde : Φt + Aj.transpose *ᵥ Φx = 0) :
    deriv (fun τ ↦ Φ x τ ⬝ᵥ U x τ) t + deriv (fun y ↦ Φ y t ⬝ᵥ (A y *ᵥ U y t)) x =
      Φx ⬝ᵥ ((A x - Aj) *ᵥ U x t) := by
  obtain ⟨hd₁, hd₂, hsum⟩ :=
    hyperbolic_system_frozen_adjoint_identity hUt hAUx hΦt hΦx hU_pde hΦ_pde
  rw [hd₁.deriv, hd₂.deriv, hsum]

/-! ### 4. Relative Lax-Friedrichs flux and continuous space-time weak GEL DG derivation -/

/-- Relative scalar transport flux $F(u) = (a - \nu)\,u$ across an interface moving at speed
$\nu$. -/
def relTransportFlux (a ν u : ℝ) : ℝ := (a - ν) * u
theorem relTransportFlux_def (a ν : ℝ) : relTransportFlux a ν = fun u ↦ (a - ν) * u := rfl
@[grind =] theorem relTransportFlux_apply (a ν u : ℝ) : relTransportFlux a ν u = (a - ν) * u := rfl

/-- Relative Lax-Friedrichs numerical flux
$\hat{F}(u^-, u^+) = \frac{1}{2}((F(u^-) + F(u^+)) + \alpha_0 (u^- - u^+))$ for
$F(u) = (a - \nu) u$. -/
noncomputable def relLaxFriedrichsFlux (a ν α0 uMinus uPlus : ℝ) : ℝ :=
  ((relTransportFlux a ν uMinus + relTransportFlux a ν uPlus) + α0 * (uMinus - uPlus)) / 2

theorem relLaxFriedrichsFlux_def (a ν α0 : ℝ) : relLaxFriedrichsFlux a ν α0 = fun uMinus uPlus ↦
    ((relTransportFlux a ν uMinus + relTransportFlux a ν uPlus) + α0 * (uMinus - uPlus)) / 2 := rfl

@[grind =] theorem relLaxFriedrichsFlux_apply (a ν α0 uMinus uPlus : ℝ) :
    relLaxFriedrichsFlux a ν α0 uMinus uPlus =
      ((relTransportFlux a ν uMinus + relTransportFlux a ν uPlus) + α0 * (uMinus - uPlus)) / 2 :=
  rfl

/-- Consistency of the relative Lax-Friedrichs flux: $\hat{F}(u, u) = (a - \nu) u$. -/
@[simp, grind =] theorem relLaxFriedrichsFlux_consistent (a ν α0 u : ℝ) :
    relLaxFriedrichsFlux a ν α0 u u = (a - ν) * u := by
  simp only [relLaxFriedrichsFlux_apply, relTransportFlux_apply]; ring

/-- Symmetric average-minus-jump form
$\hat{F}(u^-, u^+) = \frac{(a - \nu)(u^+ + u^-)}{2} - \frac{\alpha_0(u^+ - u^-)}{2}$. -/
theorem relLaxFriedrichsFlux_eq_avg_sub_jump (a ν α0 uMinus uPlus : ℝ) :
    relLaxFriedrichsFlux a ν α0 uMinus uPlus =
      ((a - ν) * (uPlus + uMinus)) / 2 - (α0 * (uPlus - uMinus)) / 2 := by
  simp only [relLaxFriedrichsFlux_apply, relTransportFlux_apply]; ring

/-- When $|a - \nu| \le \alpha_0$, `relLaxFriedrichsFlux` is nondecreasing in $u^-$. -/
theorem relLaxFriedrichsFlux_mono_left {a ν α0 : ℝ} (hα : |a - ν| ≤ α0) (uPlus : ℝ) :
    Monotone (fun uMinus ↦ relLaxFriedrichsFlux a ν α0 uMinus uPlus) := fun _ _ hu ↦ by
  have hlow : -α0 ≤ a - ν := (abs_le.mp hα).1
  simp only [relLaxFriedrichsFlux_apply, relTransportFlux_apply]; nlinarith

/-- When $|a - \nu| \le \alpha_0$, `relLaxFriedrichsFlux` is nonincreasing in $u^+$. -/
theorem relLaxFriedrichsFlux_antitone_right {a ν α0 : ℝ} (hα : |a - ν| ≤ α0) (uMinus : ℝ) :
    Antitone (fun uPlus ↦ relLaxFriedrichsFlux a ν α0 uMinus uPlus) := fun _ _ hu ↦ by
  have hhigh : a - ν ≤ α0 := (abs_le.mp hα).2
  simp only [relLaxFriedrichsFlux_apply, relTransportFlux_apply]; nlinarith

/-- Joint monotonicity of `relLaxFriedrichsFlux` when $|a - \nu| \le \alpha_0$. -/
theorem relLaxFriedrichsFlux_mono {a ν α0 uMinus₁ uMinus₂ uPlus₁ uPlus₂ : ℝ}
    (hα : |a - ν| ≤ α0) (hMinus : uMinus₁ ≤ uMinus₂) (hPlus : uPlus₂ ≤ uPlus₁) :
    relLaxFriedrichsFlux a ν α0 uMinus₁ uPlus₁ ≤ relLaxFriedrichsFlux a ν α0 uMinus₂ uPlus₂ :=
  (relLaxFriedrichsFlux_mono_left hα uPlus₁ hMinus).trans
    (relLaxFriedrichsFlux_antitone_right hα uMinus₂ hPlus)

namespace DynamicMesh1D

section WeakFormulation

variable {N : ℕ} (D : DynamicMesh1D N)

/-- Minimum spatial coordinate attained by the four corners of $\Omega_j$. -/
def trapezoidMinX (j : Fin N) : ℝ :=
  min (min (D.mesh.cellLeft j) (D.upstreamLeft j)) (min (D.mesh.cellRight j) (D.upstreamRight j))
theorem trapezoidMinX_def (j : Fin N) : D.trapezoidMinX j =
  min (min (D.mesh.cellLeft j) (D.upstreamLeft j))
    (min (D.mesh.cellRight j) (D.upstreamRight j)) := rfl

/-- Maximum spatial coordinate attained by the four corners of $\Omega_j$. -/
def trapezoidMaxX (j : Fin N) : ℝ :=
  max (max (D.mesh.cellLeft j) (D.upstreamLeft j)) (max (D.mesh.cellRight j) (D.upstreamRight j))
theorem trapezoidMaxX_def (j : Fin N) : D.trapezoidMaxX j =
  max (max (D.mesh.cellLeft j) (D.upstreamLeft j))
    (max (D.mesh.cellRight j) (D.upstreamRight j)) := rfl

/-- Closed spatial interval $[x_{\min,j}, x_{\max,j}]$ enclosing $\tilde{I}_j(t)$ on the step. -/
def trapezoidIcc (j : Fin N) : Set ℝ := Icc (D.trapezoidMinX j) (D.trapezoidMaxX j)
theorem trapezoidIcc_def (j : Fin N) :
    D.trapezoidIcc j = Icc (D.trapezoidMinX j) (D.trapezoidMaxX j) := rfl

/-- Compact rectangle $[x_{\min,j}, x_{\max,j}] \times [t_{\mathrm{Start}}, t_{\mathrm{End}}]$
enclosing $\Omega_j$. -/
def trapezoidBox (j : Fin N) : Set (ℝ × ℝ) := D.trapezoidIcc j ×ˢ Icc D.tStart D.tEnd
theorem trapezoidBox_def (j : Fin N) :
    D.trapezoidBox j = D.trapezoidIcc j ×ˢ Icc D.tStart D.tEnd := rfl

/-- For every $t \in [t_{\mathrm{Start}}, t_{\mathrm{End}}]$, $\tilde{x}_{j-1/2}(t)$ lies in
`trapezoidIcc`. -/
theorem dynLeft_mem_trapezoidIcc (j : Fin N) {t : ℝ} (ht : t ∈ Icc D.tStart D.tEnd) :
    D.dynLeft j t ∈ D.trapezoidIcc j := by
  have hid : (D.tEnd - D.tStart) * D.dynLeft j t =
      (D.tEnd - t) * D.upstreamLeft j + (t - D.tStart) * D.mesh.cellLeft j := by
    rw [dynLeft_def, dynNode_def, upstreamLeft_eq, MeshPartition1D.cellLeft_def, dt_def]; ring
  obtain ⟨h₁, h₂⟩ := affine_mem_Icc_of_endpoints D.ht ht hid
  rw [min_comm] at h₁; rw [max_comm] at h₂
  exact ⟨(min_le_left _ _).trans h₁, h₂.trans (le_max_left _ _)⟩

/-- For every $t \in [t_{\mathrm{Start}}, t_{\mathrm{End}}]$, $\tilde{x}_{j+1/2}(t)$ lies in
`trapezoidIcc`. -/
theorem dynRight_mem_trapezoidIcc (j : Fin N) {t : ℝ} (ht : t ∈ Icc D.tStart D.tEnd) :
    D.dynRight j t ∈ D.trapezoidIcc j := by
  have hid : (D.tEnd - D.tStart) * D.dynRight j t =
      (D.tEnd - t) * D.upstreamRight j + (t - D.tStart) * D.mesh.cellRight j := by
    rw [dynRight_def, dynNode_def, upstreamRight_eq, MeshPartition1D.cellRight_def, dt_def]; ring
  obtain ⟨h₁, h₂⟩ := affine_mem_Icc_of_endpoints D.ht ht hid
  rw [min_comm] at h₁; rw [max_comm] at h₂
  exact ⟨(min_le_right _ _).trans h₁, h₂.trans (le_max_right _ _)⟩

/-- Continuous semi-discrete weak GEL DG identity on a moving cell $\tilde{I}_j(t)$. -/
theorem hasDerivWithinAt_weak_geldg {j : Fin N} {a u ut aux ψ ψt ψx : ℝ → ℝ → ℝ} {αj t : ℝ}
    (ha : ContinuousOn a.uncurry (D.trapezoidBox j))
    (hu : ContinuousOn u.uncurry (D.trapezoidBox j))
    (hut : ContinuousOn ut.uncurry (D.trapezoidBox j))
    (haux : ContinuousOn aux.uncurry (D.trapezoidBox j))
    (hψ : ContinuousOn ψ.uncurry (D.trapezoidBox j))
    (hψt : ContinuousOn ψt.uncurry (D.trapezoidBox j))
    (hψx : ContinuousOn ψx.uncurry (D.trapezoidBox j))
    (hu_t : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun s ↦ u x s) (ut x τ) (Icc D.tStart D.tEnd) τ)
    (hau_x : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun y ↦ a y τ * u y τ) (aux x τ) (D.trapezoidIcc j) x)
    (hψ_t : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun s ↦ ψ x s) (ψt x τ) (Icc D.tStart D.tEnd) τ)
    (hψ_x : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun y ↦ ψ y τ) (ψx x τ) (D.trapezoidIcc j) x)
    (hu_pde : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd, ut x τ + aux x τ = 0)
    (hψ_pde : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd, ψt x τ + αj * ψx x τ = 0)
    (ht : t ∈ Icc D.tStart D.tEnd) :
    HasDerivWithinAt (fun τ ↦ ∫ x in D.dynLeft j τ..D.dynRight j τ, u x τ * ψ x τ)
      (-relTransportFlux (a (D.dynRight j t) t) (D.interfaceVel j.succ) (u (D.dynRight j t) t) *
          ψ (D.dynRight j t) t +
        relTransportFlux (a (D.dynLeft j t) t) (D.interfaceVel j.castSucc) (u (D.dynLeft j t) t) *
          ψ (D.dynLeft j t) t +
        ∫ x in D.dynLeft j t..D.dynRight j t, (a x t - αj) * u x t * ψx x t)
      (Icc D.tStart D.tEnd) t := by
  rw [trapezoidBox_def, trapezoidIcc_def] at ha hu hut haux hψ hψt hψx
  set L : ℝ := D.dynLeft j t; set R : ℝ := D.dynRight j t
  have hL := D.dynLeft_mem_trapezoidIcc j ht; have hR := D.dynRight_mem_trapezoidIcc j ht
  have hsub : uIcc L R ⊆ D.trapezoidIcc j := uIcc_subset_Icc hL hR
  have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
    (F := fun x τ ↦ u x τ * ψ x τ) (Ft := fun x τ ↦ ut x τ * ψ x τ + u x τ * ψt x τ)
    (hu.mul hψ) ((hut.mul hψ).add (hu.mul hψt))
    (fun x hx τ hτ ↦ (hu_t x hx τ hτ).mul (hψ_t x hx τ hτ)) ht
    (eventually_mem_nhdsWithin.mono fun _ hτ ↦ D.dynLeft_mem_trapezoidIcc j hτ)
    (eventually_mem_nhdsWithin.mono fun _ hτ ↦ D.dynRight_mem_trapezoidIcc j hτ)
    (D.hasDerivAt_dynNode j.castSucc t).hasDerivWithinAt
    (D.hasDerivAt_dynNode j.succ t).hasDerivWithinAt
  refine hleib.congr_deriv ?_
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (a := L) (b := R) (u := fun x ↦ a x t * u x t) (u' := fun x ↦ aux x t)
    (v := fun x ↦ ψ x t) (v' := fun x ↦ ψx x t)
    (fun x hx ↦ (hau_x x (hsub hx) t ht).mono hsub)
    (fun x hx ↦ (hψ_x x (hsub hx) t ht).mono hsub)
    (intervalIntegral.intervalIntegrable_slice_left haux hL hR ht)
    (intervalIntegral.intervalIntegrable_slice_left hψx hL hR ht)
  have hint_congr : (∫ x in L..R, (ut x t * ψ x t + u x t * ψt x t)) =
      ∫ x in L..R, ((a x t - αj) * u x t * ψx x t -
        (aux x t * ψ x t + (a x t * u x t) * ψx x t)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [eq_neg_of_add_eq_zero_left (hu_pde x (hsub hx) t ht),
      eq_neg_of_add_eq_zero_left (hψ_pde x (hsub hx) t ht)]; ring
  have hint_vol : IntervalIntegrable (fun x ↦ (a x t - αj) * u x t * ψx x t) volume L R :=
    intervalIntegral.intervalIntegrable_slice_left
      (F := fun x τ ↦ (a x τ - αj) * u x τ * ψx x τ)
      (((ha.sub continuousOn_const).mul hu).mul hψx) hL hR ht
  have hint_tot : IntervalIntegrable
      (fun x ↦ aux x t * ψ x t + (a x t * u x t) * ψx x t) volume L R :=
    intervalIntegral.intervalIntegrable_slice_left
      (F := fun x τ ↦ aux x τ * ψ x τ + (a x τ * u x τ) * ψx x τ)
      ((haux.mul hψ).add ((ha.mul hu).mul hψx)) hL hR ht
  rw [hint_congr, intervalIntegral.integral_sub hint_vol hint_tot,
    intervalIntegral.integral_add
      (intervalIntegral.intervalIntegrable_slice_left
        (F := fun x τ ↦ aux x τ * ψ x τ) (haux.mul hψ) hL hR ht)
      (intervalIntegral.intervalIntegrable_slice_left
        (F := fun x τ ↦ (a x τ * u x τ) * ψx x τ) ((ha.mul hu).mul hψx) hL hR ht), hibp]
  simp only [relTransportFlux_apply, L, R, dynLeft_def, dynRight_def]; ring

/-- Time-integrated continuous weak GEL DG identity over $[t_{\mathrm{Start}}, t_{\mathrm{End}}]$.
-/
theorem integral_weak_geldg {j : Fin N} {a u ut aux ψ ψt ψx : ℝ → ℝ → ℝ} {αj : ℝ}
    (ha : ContinuousOn a.uncurry (D.trapezoidBox j))
    (hu : ContinuousOn u.uncurry (D.trapezoidBox j))
    (hut : ContinuousOn ut.uncurry (D.trapezoidBox j))
    (haux : ContinuousOn aux.uncurry (D.trapezoidBox j))
    (hψ : ContinuousOn ψ.uncurry (D.trapezoidBox j))
    (hψt : ContinuousOn ψt.uncurry (D.trapezoidBox j))
    (hψx : ContinuousOn ψx.uncurry (D.trapezoidBox j))
    (hu_t : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun s ↦ u x s) (ut x τ) (Icc D.tStart D.tEnd) τ)
    (hau_x : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun y ↦ a y τ * u y τ) (aux x τ) (D.trapezoidIcc j) x)
    (hψ_t : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun s ↦ ψ x s) (ψt x τ) (Icc D.tStart D.tEnd) τ)
    (hψ_x : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun y ↦ ψ y τ) (ψx x τ) (D.trapezoidIcc j) x)
    (hu_pde : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd, ut x τ + aux x τ = 0)
    (hψ_pde : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd, ψt x τ + αj * ψx x τ = 0) :
    (∫ x in D.mesh.cellLeft j..D.mesh.cellRight j, u x D.tEnd * ψ x D.tEnd) -
      (∫ x in D.upstreamLeft j..D.upstreamRight j, u x D.tStart * ψ x D.tStart) =
      ∫ t in D.tStart..D.tEnd,
        (-relTransportFlux (a (D.dynRight j t) t) (D.interfaceVel j.succ) (u (D.dynRight j t) t) *
            ψ (D.dynRight j t) t +
          relTransportFlux (a (D.dynLeft j t) t) (D.interfaceVel j.castSucc) (u (D.dynLeft j t) t) *
            ψ (D.dynLeft j t) t +
          ∫ x in D.dynLeft j t..D.dynRight j t, (a x t - αj) * u x t * ψx x t) := by
  have hd := fun (t : ℝ) (ht : t ∈ Icc D.tStart D.tEnd) ↦
    D.hasDerivWithinAt_weak_geldg ha hu hut haux hψ hψt hψx hu_t hau_x hψ_t hψ_x hu_pde hψ_pde ht
  have hL_cont : ContinuousOn (D.dynLeft j) (Icc D.tStart D.tEnd) :=
    fun t _ ↦ (D.hasDerivAt_dynNode j.castSucc t).continuousAt.continuousWithinAt
  have hR_cont : ContinuousOn (D.dynRight j) (Icc D.tStart D.tEnd) :=
    fun t _ ↦ (D.hasDerivAt_dynNode j.succ t).continuousAt.continuousWithinAt
  have hL_map : MapsTo (fun t ↦ (D.dynLeft j t, t)) (Icc D.tStart D.tEnd) (D.trapezoidBox j) :=
    fun t ht ↦ ⟨D.dynLeft_mem_trapezoidIcc j ht, ht⟩
  have hR_map : MapsTo (fun t ↦ (D.dynRight j t, t)) (Icc D.tStart D.tEnd) (D.trapezoidBox j) :=
    fun t ht ↦ ⟨D.dynRight_mem_trapezoidIcc j ht, ht⟩
  have hL_prod := hL_cont.prodMk (continuousOn_id (s := Icc D.tStart D.tEnd))
  have hR_prod := hR_cont.prodMk (continuousOn_id (s := Icc D.tStart D.tEnd))
  have hbndR : ContinuousOn
      (fun t ↦ -relTransportFlux (a (D.dynRight j t) t) (D.interfaceVel j.succ)
        (u (D.dynRight j t) t) * ψ (D.dynRight j t) t) (Icc D.tStart D.tEnd) := by
    simp only [relTransportFlux_apply]
    exact (((ha.comp hR_prod hR_map).sub continuousOn_const).mul
      (hu.comp hR_prod hR_map)).neg.mul (hψ.comp hR_prod hR_map)
  have hbndL : ContinuousOn
      (fun t ↦ relTransportFlux (a (D.dynLeft j t) t) (D.interfaceVel j.castSucc)
        (u (D.dynLeft j t) t) * ψ (D.dynLeft j t) t) (Icc D.tStart D.tEnd) := by
    simp only [relTransportFlux_apply]
    exact (((ha.comp hL_prod hL_map).sub continuousOn_const).mul
      (hu.comp hL_prod hL_map)).mul (hψ.comp hL_prod hL_map)
  have hvol : ContinuousOn
      (fun t ↦ ∫ x in D.dynLeft j t..D.dynRight j t, (a x t - αj) * u x t * ψx x t)
      (Icc D.tStart D.tEnd) := by
    rw [trapezoidBox_def, trapezoidIcc_def] at ha hu hψx
    exact intervalIntegral.continuousOn_integral_of_continuousOn
      (F := fun x t ↦ (a x t - αj) * u x t * ψx x t)
      (((ha.sub continuousOn_const).mul hu).mul hψx) hL_cont hR_cont
      (fun t ht ↦ D.dynLeft_mem_trapezoidIcc j ht) (fun t ht ↦ D.dynRight_mem_trapezoidIcc j ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le D.ht.le
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ ((hd t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (((hbndR.add hbndL).add hvol).intervalIntegrable_of_Icc D.ht.le)
  simpa [dynLeft_tEnd, dynRight_tEnd, upstreamLeft_def, upstreamRight_def] using hftc.symm

/-- Reference-cell pullback of the continuous semi-discrete weak GEL DG identity onto $I_j$. -/
theorem hasDerivWithinAt_weak_geldg_ref {j : Fin N} {a u ut aux ψ ψt ψx : ℝ → ℝ → ℝ} {αj t : ℝ}
    (ha : ContinuousOn a.uncurry (D.trapezoidBox j))
    (hu : ContinuousOn u.uncurry (D.trapezoidBox j))
    (hut : ContinuousOn ut.uncurry (D.trapezoidBox j))
    (haux : ContinuousOn aux.uncurry (D.trapezoidBox j))
    (hψ : ContinuousOn ψ.uncurry (D.trapezoidBox j))
    (hψt : ContinuousOn ψt.uncurry (D.trapezoidBox j))
    (hψx : ContinuousOn ψx.uncurry (D.trapezoidBox j))
    (hu_t : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun s ↦ u x s) (ut x τ) (Icc D.tStart D.tEnd) τ)
    (hau_x : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun y ↦ a y τ * u y τ) (aux x τ) (D.trapezoidIcc j) x)
    (hψ_t : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun s ↦ ψ x s) (ψt x τ) (Icc D.tStart D.tEnd) τ)
    (hψ_x : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun y ↦ ψ y τ) (ψx x τ) (D.trapezoidIcc j) x)
    (hu_pde : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd, ut x τ + aux x τ = 0)
    (hψ_pde : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd, ψt x τ + αj * ψx x τ = 0)
    (ht : t ∈ Icc D.tStart D.tEnd) :
    HasDerivWithinAt
      (fun τ ↦ ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
        u (D.refToDyn j τ ξ) τ * ψ (D.refToDyn j τ ξ) τ *
          (D.dynCellWidth j τ / D.mesh.cellWidth j))
      (-relTransportFlux (a (D.refToDyn j t (D.mesh.cellRight j)) t) (D.interfaceVel j.succ)
          (u (D.refToDyn j t (D.mesh.cellRight j)) t) *
          ψ (D.refToDyn j t (D.mesh.cellRight j)) t +
        relTransportFlux (a (D.refToDyn j t (D.mesh.cellLeft j)) t) (D.interfaceVel j.castSucc)
          (u (D.refToDyn j t (D.mesh.cellLeft j)) t) *
          ψ (D.refToDyn j t (D.mesh.cellLeft j)) t +
        ∫ ξ in D.mesh.cellLeft j..D.mesh.cellRight j,
          (a (D.refToDyn j t ξ) t - αj) * u (D.refToDyn j t ξ) t *
            (ψx (D.refToDyn j t ξ) t * (D.dynCellWidth j t / D.mesh.cellWidth j)))
      (Icc D.tStart D.tEnd) t := by
  have hphys := D.hasDerivWithinAt_weak_geldg ha hu hut haux hψ hψt hψx hu_t hau_x hψ_t hψ_x
    hu_pde hψ_pde ht
  have hlhs := fun τ ↦ D.intervalIntegral_dyn_eq_ref j τ (fun x ↦ u x τ * ψ x τ)
  have hrhs_vol := D.intervalIntegral_dyn_eq_ref j t (fun x ↦ (a x t - αj) * u x t * ψx x t)
  refine (hphys.congr (fun τ _ ↦ (hlhs τ).symm) (hlhs t).symm).congr_deriv ?_
  rw [hrhs_vol]; simp only [refToDyn_cellRight, refToDyn_cellLeft, mul_assoc]

/-- Specialization of `integral_weak_geldg` to $\psi = \mathrm{geldgAdjointSol}\,\Psi$ for any
continuously differentiable terminal test function $\Psi$. -/
theorem integral_weak_geldg_adjointSol {j : Fin N} {a u ut aux : ℝ → ℝ → ℝ} {Ψ Ψ' : ℝ → ℝ}
    {αj : ℝ} (ha : ContinuousOn a.uncurry (D.trapezoidBox j))
    (hu : ContinuousOn u.uncurry (D.trapezoidBox j))
    (hut : ContinuousOn ut.uncurry (D.trapezoidBox j))
    (haux : ContinuousOn aux.uncurry (D.trapezoidBox j))
    (hu_t : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun s ↦ u x s) (ut x τ) (Icc D.tStart D.tEnd) τ)
    (hau_x : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd,
      HasDerivWithinAt (fun y ↦ a y τ * u y τ) (aux x τ) (D.trapezoidIcc j) x)
    (hu_pde : ∀ x ∈ D.trapezoidIcc j, ∀ τ ∈ Icc D.tStart D.tEnd, ut x τ + aux x τ = 0)
    (hΨ_cont : Continuous Ψ) (hΨ'_cont : Continuous Ψ')
    (hΨ_deriv : ∀ z : ℝ, HasDerivAt Ψ (Ψ' z) z) :
    (∫ x in D.mesh.cellLeft j..D.mesh.cellRight j, u x D.tEnd * Ψ x) -
      (∫ x in D.upstreamLeft j..D.upstreamRight j, u x D.tStart * Ψ (x + αj * D.dt)) =
      ∫ t in D.tStart..D.tEnd,
        (-relTransportFlux (a (D.dynRight j t) t) (D.interfaceVel j.succ) (u (D.dynRight j t) t) *
            geldgAdjointSol Ψ D.tEnd αj (D.dynRight j t) t +
          relTransportFlux (a (D.dynLeft j t) t) (D.interfaceVel j.castSucc) (u (D.dynLeft j t) t) *
            geldgAdjointSol Ψ D.tEnd αj (D.dynLeft j t) t +
          ∫ x in D.dynLeft j t..D.dynRight j t,
            (a x t - αj) * u x t * Ψ' (x - αj * (t - D.tEnd))) := by
  have hfoot : Continuous (fun p : ℝ × ℝ ↦ p.1 - αj * (p.2 - D.tEnd)) :=
    continuous_fst.sub (continuous_const.mul (continuous_snd.sub continuous_const))
  have hψ : ContinuousOn (geldgAdjointSol Ψ D.tEnd αj).uncurry (D.trapezoidBox j) :=
    (hΨ_cont.comp hfoot).continuousOn
  have hψx : ContinuousOn (Function.uncurry fun x t ↦ Ψ' (x - αj * (t - D.tEnd)))
      (D.trapezoidBox j) := (hΨ'_cont.comp hfoot).continuousOn
  have hmain := D.integral_weak_geldg (ψt := fun x t ↦ -αj * Ψ' (x - αj * (t - D.tEnd)))
    ha hu hut haux hψ (continuousOn_const.mul hψx) hψx hu_t hau_x
    (fun _ _ _ _ ↦ (hasDerivAt_geldgAdjointSol_t (hΨ_deriv _)).hasDerivWithinAt)
    (fun _ _ _ _ ↦ (hasDerivAt_geldgAdjointSol_x (hΨ_deriv _)).hasDerivWithinAt)
    hu_pde (fun _ _ _ _ ↦ by ring)
  have hstart : ∀ x : ℝ, geldgAdjointSol Ψ D.tEnd αj x D.tStart = Ψ (x + αj * D.dt) := fun x ↦ by
    rw [geldgAdjointSol_apply, dt_def]; congr 1; ring
  simpa [geldgAdjointSol_tEnd, hstart] using hmain

end WeakFormulation

end DynamicMesh1D

/-! ### 5. Inflow boundary ghost-cell characteristic Green formula -/

/-- Inflow ghost-cell characteristic Green formula: if $X : [t_n, t^\star] \to [A, B]$ is a forward
characteristic curve satisfying $X(t_n) = x_{\mathrm{ghostLeft}}$, $X(t^\star) = x_b$, and
$X'(t) = a(X(t), t)$, while $\partial_t u + \partial_x(a u) = 0$ and
$\partial_t \psi + a \partial_x \psi = 0$ with $\psi(x, t_n) = \Psi(x)$ on the ghost cell, then
$\int_{x_{\mathrm{ghostLeft}}}^{x_b} u(x, t_n)\,\Psi(x)\,\mathrm{d}x =
\int_{t_n}^{t^\star} a(x_b, t)\,u(x_b, t)\,\psi(x_b, t)\,\mathrm{d}t$. -/
theorem inflow_ghost_characteristic_green {A B tn tStar xGhostLeft xb : ℝ}
    {X : ℝ → ℝ} {a u ut aux ψ ψt ψx : ℝ → ℝ → ℝ} {Ψ : ℝ → ℝ}
    (ht : tn ≤ tStar) (hxb : xb ∈ Icc A B) (hX_tn : X tn = xGhostLeft) (hX_tStar : X tStar = xb)
    (hX_mem : MapsTo X (Icc tn tStar) (Icc A B))
    (hX_deriv : ∀ t ∈ Icc tn tStar, HasDerivWithinAt X (a (X t) t) (Icc tn tStar) t)
    (ha : ContinuousOn a.uncurry (Icc A B ×ˢ Icc tn tStar))
    (hu : ContinuousOn u.uncurry (Icc A B ×ˢ Icc tn tStar))
    (hut : ContinuousOn ut.uncurry (Icc A B ×ˢ Icc tn tStar))
    (haux : ContinuousOn aux.uncurry (Icc A B ×ˢ Icc tn tStar))
    (hψ : ContinuousOn ψ.uncurry (Icc A B ×ˢ Icc tn tStar))
    (hψt : ContinuousOn ψt.uncurry (Icc A B ×ˢ Icc tn tStar))
    (hψx : ContinuousOn ψx.uncurry (Icc A B ×ˢ Icc tn tStar))
    (hu_t : ∀ x ∈ Icc A B, ∀ t ∈ Icc tn tStar,
      HasDerivWithinAt (fun τ ↦ u x τ) (ut x t) (Icc tn tStar) t)
    (hau_x : ∀ x ∈ Icc A B, ∀ t ∈ Icc tn tStar,
      HasDerivWithinAt (fun y ↦ a y t * u y t) (aux x t) (Icc A B) x)
    (hψ_t : ∀ x ∈ Icc A B, ∀ t ∈ Icc tn tStar,
      HasDerivWithinAt (fun τ ↦ ψ x τ) (ψt x t) (Icc tn tStar) t)
    (hψ_x : ∀ x ∈ Icc A B, ∀ t ∈ Icc tn tStar,
      HasDerivWithinAt (fun y ↦ ψ y t) (ψx x t) (Icc A B) x)
    (hu_pde : ∀ x ∈ Icc A B, ∀ t ∈ Icc tn tStar, ut x t + aux x t = 0)
    (hψ_pde : ∀ x ∈ Icc A B, ∀ t ∈ Icc tn tStar, ψt x t + a x t * ψx x t = 0)
    (hψ_init : ∀ x ∈ uIcc xGhostLeft xb, ψ x tn = Ψ x) :
    (∫ x in xGhostLeft..xb, u x tn * Ψ x) = ∫ t in tn..tStar, a xb t * u xb t * ψ xb t := by
  set I : ℝ → ℝ := fun t ↦ ∫ x in X t..xb, u x t * ψ x t
  have hI_deriv : ∀ t ∈ Icc tn tStar,
      HasDerivWithinAt I (-(a xb t * u xb t * ψ xb t)) (Icc tn tStar) t := by
    intro t ht_mem
    have hXt : X t ∈ Icc A B := hX_mem ht_mem
    have hsub : uIcc (X t) xb ⊆ Icc A B := uIcc_subset_Icc hXt hxb
    have hleib := intervalIntegral.hasDerivWithinAt_integral_lower_of_continuousOn
      (F := fun x τ ↦ u x τ * ψ x τ) (Ft := fun x τ ↦ ut x τ * ψ x τ + u x τ * ψt x τ)
      (hu.mul hψ) ((hut.mul hψ).add (hu.mul hψt))
      (fun x hx τ hτ ↦ (hu_t x hx τ hτ).mul (hψ_t x hx τ hτ)) hxb ht_mem
      (eventually_mem_nhdsWithin.mono fun _ hτ ↦ hX_mem hτ) (hX_deriv t ht_mem)
    refine hleib.congr_deriv ?_
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt
      (a := X t) (b := xb) (u := fun x ↦ a x t * u x t) (u' := fun x ↦ aux x t)
      (v := fun x ↦ ψ x t) (v' := fun x ↦ ψx x t)
      (fun x hx ↦ (hau_x x (hsub hx) t ht_mem).mono hsub)
      (fun x hx ↦ (hψ_x x (hsub hx) t ht_mem).mono hsub)
      (intervalIntegral.intervalIntegrable_slice_left haux hXt hxb ht_mem)
      (intervalIntegral.intervalIntegrable_slice_left hψx hXt hxb ht_mem)
    have hint_neg : (∫ x in X t..xb, (ut x t * ψ x t + u x t * ψt x t)) =
        -(∫ x in X t..xb, (aux x t * ψ x t + (a x t * u x t) * ψx x t)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [eq_neg_of_add_eq_zero_left (hu_pde x (hsub hx) t ht_mem),
        eq_neg_of_add_eq_zero_left (hψ_pde x (hsub hx) t ht_mem)]; ring
    rw [hint_neg, hibp]; ring
  have hxb_cont : ContinuousOn (fun t ↦ -(a xb t * u xb t * ψ xb t)) (Icc tn tStar) :=
    (((ha.mul hu).mul hψ).neg).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ ht_mem ↦ ⟨hxb, ht_mem⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    (fun t ht_mem ↦ (hI_deriv t ht_mem).continuousWithinAt)
    (fun t ht_mem ↦ ((hI_deriv t (Ioo_subset_Icc_self ht_mem)).hasDerivAt
      (Icc_mem_nhds ht_mem.1 ht_mem.2)).hasDerivWithinAt)
    (hxb_cont.intervalIntegrable_of_Icc ht)
  have hI_end : I tStar = 0 := by simp [I, hX_tStar]
  have hI_start : I tn = ∫ x in xGhostLeft..xb, u x tn * Ψ x := by
    simp only [I, hX_tn]
    exact intervalIntegral.integral_congr fun x hx ↦ by rw [hψ_init x hx]
  rw [intervalIntegral.integral_neg, hI_end, hI_start, zero_sub, neg_inj] at hftc
  exact hftc.symm

/-- Concrete non-vacuity witness for `inflow_ghost_characteristic_green` on $u_t + u_x = 0$ with
$u(x, t) = t - x$, $\psi(x, t) = x - t$, ghost cell $[-1, 0]$ at $t_n = 0$, and characteristic
$X(t) = t - 1$ reaching $x_b = 0$ at $t^\star = 1$. -/
theorem inflow_ghost_characteristic_green_witness :
    (∫ x in (-1 : ℝ)..0, (0 - x) * x) = ∫ t in (0 : ℝ)..1, 1 * (t - 0) * (0 - t) :=
  inflow_ghost_characteristic_green (A := -1) (B := 0) (tn := 0) (tStar := 1)
    (xGhostLeft := -1) (xb := 0) (X := fun t ↦ t - 1) (a := fun _ _ ↦ 1)
    (u := fun x t ↦ t - x) (ut := fun _ _ ↦ 1) (aux := fun _ _ ↦ -1)
    (ψ := fun x t ↦ x - t) (ψt := fun _ _ ↦ -1) (ψx := fun _ _ ↦ 1) (Ψ := id)
    zero_le_one ⟨by norm_num, le_rfl⟩ (by norm_num) (by norm_num)
    (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t _ ↦ ((hasDerivAt_id t).sub_const 1).hasDerivWithinAt)
    continuousOn_const (continuous_snd.sub continuous_fst).continuousOn
    continuousOn_const continuousOn_const
    (continuous_fst.sub continuous_snd).continuousOn continuousOn_const continuousOn_const
    (fun x _ t _ ↦ ((hasDerivAt_id t).sub_const x).hasDerivWithinAt)
    (fun x _ t _ ↦ ((((hasDerivAt_id x).const_sub t).const_mul 1).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun x _ t _ ↦ (((hasDerivAt_id t).const_sub x).congr_deriv (by ring)).hasDerivWithinAt)
    (fun x _ t _ ↦ ((hasDerivAt_id x).sub_const t).hasDerivWithinAt)
    (fun _ _ _ _ ↦ by ring) (fun _ _ _ _ ↦ by ring) (fun x _ ↦ by simp)

end Papers.arxiv_2102_11383
