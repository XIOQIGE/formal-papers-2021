module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhao Huang, "Improved Fast Iterative
   Algorithm for Eikonal Equation for GPU Computing", arXiv:2106.15869,
   https://arxiv.org/abs/2106.15869. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15869.GridOperators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Algorithm 2: Improved Fast Iterative Method (iFIM) and Convergence Analysis

This module formalizes the complete three-stage Improved Fast Iterative Method (Algorithm 2 and
Section 3.2) of Yuhao Huang's *Improved Fast Iterative Algorithm for Eikonal Equation for GPU
Computing* (`arXiv:2106.15869`):

1. **Step 1 — Initialization (`ifimInit`)**: sets $\varphi = \varphi_0$ on the boundary set $S_0$,
   $\varphi = +\infty$ (`⊤`) on $\Omega \setminus S_0$, $\mathrm{Source}_0 = S_0$, and
   $\mathrm{Active}_0$ equal to the free grid neighbors of $S_0$; proves disjointness and the
   discrete Godunov supersolution property.
2. **Step 2 — Parallel Active Update (`ifimUpdateStep`, `ifimUpdateRun`)**: updates all nodes in
   $\mathrm{Active}$ simultaneously via `gridGodunovOp` without checking neighbor convergence
   (Section 3.2.1), moving converged nodes ($\tilde{\varphi}_x = \varphi_x$) into $\mathrm{Source}$
   and activating their unvisited neighbors in $\Omega \setminus (\mathrm{Active} \cup
   \mathrm{Source})$; proves partition invariants, monotone descent, supersolution preservation,
   and exact fixed-point sufficiency when $\mathrm{Source}$ remains fixed at termination
   (Fig. 13 / Example 1).
3. **Step 3 — Parallel Remedy Relaxation (`ifimRemedyInit`, `ifimRemedyStep`, `ifimRemedyRun`)**:
   scans all free nodes for residual discrepancies ($\tilde{\varphi}_x \neq \varphi_x$) to build
   $\mathrm{Remedy}_0$, then iteratively updates $\mathrm{Remedy}$ in parallel while reactivating
   neighbors of strictly decreasing nodes (Section 3.2.2).
4. **Finite-Step Termination and Global Fixed-Point Convergence**: proves that Step 3 preserves the
   remedy invariant, terminates in at most $|\Omega| + 1$ synchronous iterations
   (`ifimRemedyRun_remedy_eq_empty`), and produces the unique discrete Godunov fixed point on
   $\Omega$ (`ifimRemedyRun_isFixedPoint`, `ifim_endToEnd_eq_unique_fixedPoint`).

## Main declarations

- `Papers.arxiv_2106_15869.IfimIterate`,
  `Papers.arxiv_2106_15869.ifimInit`,
  `Papers.arxiv_2106_15869.ifimInit_disjoint`,
  `Papers.arxiv_2106_15869.ifimInit_subset`,
  `Papers.arxiv_2106_15869.ifimInit_supersolution`.
- `Papers.arxiv_2106_15869.ifimUpdateStep`,
  `Papers.arxiv_2106_15869.ifimUpdateRun`,
  `Papers.arxiv_2106_15869.ifimUpdateStep_disjoint`,
  `Papers.arxiv_2106_15869.ifimUpdateStep_subset`,
  `Papers.arxiv_2106_15869.ifimUpdateStep_le`,
  `Papers.arxiv_2106_15869.ifimUpdateStep_supersolution`,
  `Papers.arxiv_2106_15869.ifimUpdateRun_supersolution`,
  `Papers.arxiv_2106_15869.isGridGodunovFixedPoint_of_active_empty_and_source_fixed`.
- `Papers.arxiv_2106_15869.RemedyIterate`,
  `Papers.arxiv_2106_15869.ifimRemedyInit`,
  `Papers.arxiv_2106_15869.ifimRemedyStep`,
  `Papers.arxiv_2106_15869.ifimRemedyRun`,
  `Papers.arxiv_2106_15869.IsRemedyInvariant`,
  `Papers.arxiv_2106_15869.ifimRemedyInit_invariant`,
  `Papers.arxiv_2106_15869.ifimRemedyStep_invariant`,
  `Papers.arxiv_2106_15869.ifimRemedyRun_invariant`.
- `Papers.arxiv_2106_15869.ifimRemedyRun_remedy_eq_empty`,
  `Papers.arxiv_2106_15869.ifimRemedyRun_isFixedPoint`,
  `Papers.arxiv_2106_15869.ifim_endToEnd_eq_unique_fixedPoint`.

## Source correspondence

- `paper1.tex` (`arXiv:2106.15869`):
  - Section 3.1.2, Algorithm 2, Step 1 (Variable Define & Initialization): `IfimIterate`,
    `ifimInit`, `ifimInit_disjoint`, `ifimInit_subset`, `ifimInit_supersolution`.
  - Section 3.1.2, Algorithm 2, Step 2 & Section 3.2.1 (Parallel Update Step):
    `ifimUpdateStep`, `ifimUpdateRun`, `ifimUpdateStep_disjoint`, `ifimUpdateStep_subset`,
    `ifimUpdateStep_le`, `ifimUpdateStep_supersolution`, `ifimUpdateRun_supersolution`,
    `isGridGodunovFixedPoint_of_active_empty_and_source_fixed`.
  - Section 3.1.2, Algorithm 2, Step 3 & Section 3.2.2 (Parallel Remedy Step):
    `RemedyIterate`, `ifimRemedyInit`, `ifimRemedyStep`, `ifimRemedyRun`, `IsRemedyInvariant`,
    `ifimRemedyInit_invariant`, `ifimRemedyStep_invariant`, `ifimRemedyRun_invariant`,
    `ifimRemedyRun_remedy_eq_empty`, `ifimRemedyRun_isFixedPoint`,
    `ifim_endToEnd_eq_unique_fixedPoint`.

## Formalization Notes

None.
-/

public section

noncomputable section

open PaperLib.NumericalAnalysis

namespace Papers.arxiv_2106_15869

/-! ### 1. Algorithm 2, Step 1: Variable Initialization -/

section Step1Init

/-- Current grid field and $(\mathrm{Source}, \mathrm{Active})$ narrow-band sets during Step 2
of Algorithm 2. -/
@[ext] structure IfimIterate (d : ℕ) where
  /-- Current arrival-time values $\varphi(x) \in \mathbb{R} \cup \{+\infty\}$. -/
  phi : GridCoord d → WithTop ℝ
  /-- Set of converged / boundary source nodes. -/
  source : Finset (GridCoord d)
  /-- Narrow-band set of active nodes currently being updated. -/
  active : Finset (GridCoord d)

/-- **Algorithm 2, Step 1 (Initialization)**: assigns $\varphi_0$ on $S_0$ and $+\infty$ (`⊤`)
elsewhere, sets $\mathrm{Source}_0 = S_0$, and initializes $\mathrm{Active}_0$ to all free
grid neighbors of $S_0$. -/
@[expose] def ifimInit {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (φ₀ : GridCoord d → WithTop ℝ) :
    IfimIterate d where
  phi := fun x ↦ if x ∈ S₀ then φ₀ x else ⊤
  source := S₀
  active := S₀.biUnion (axialNeighbors Ω) \ S₀

@[simp] theorem ifimInit_eq {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (φ₀ : GridCoord d → WithTop ℝ) :
    ifimInit Ω S₀ φ₀ =
      { phi := fun x ↦ if x ∈ S₀ then φ₀ x else ⊤
        source := S₀
        active := S₀.biUnion (axialNeighbors Ω) \ S₀ } := rfl

/-- In `ifimInit`, `source` and `active` are disjoint. -/
theorem ifimInit_disjoint {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (φ₀ : GridCoord d → WithTop ℝ) :
    Disjoint (ifimInit Ω S₀ φ₀).source (ifimInit Ω S₀ φ₀).active :=
  Finset.disjoint_sdiff

/-- When $S_0 \subseteq \Omega$, `(ifimInit Ω S₀ φ₀).source ∪ (ifimInit Ω S₀ φ₀).active ⊆ Ω`. -/
theorem ifimInit_subset {d : ℕ} {Ω S₀ : Finset (GridCoord d)} (hS : S₀ ⊆ Ω)
    (φ₀ : GridCoord d → WithTop ℝ) :
    (ifimInit Ω S₀ φ₀).source ∪ (ifimInit Ω S₀ φ₀).active ⊆ Ω := by
  intro x hx
  rcases Finset.mem_union.mp hx with hxS | hxA
  · exact hS hxS
  · obtain ⟨hxU, -⟩ := Finset.mem_sdiff.mp hxA
    obtain ⟨y, -, hxy⟩ := Finset.mem_biUnion.mp hxU
    exact (mem_axialNeighbors_iff.mp hxy).1

/-- `(ifimInit Ω S₀ φ₀).phi` is a discrete Godunov supersolution on $\Omega$. -/
theorem ifimInit_supersolution {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    (Δ : Fin d → ℝ) (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) :
    IsGridGodunovSupersolution Ω S₀ Δ F φ₀ (ifimInit Ω S₀ φ₀).phi := by
  refine ⟨fun x hxS ↦ by simp [ifimInit, hxS], fun x hxΩ ↦ ?_⟩
  by_cases hxS : x ∈ S₀
  · simp [ifimInit, hxS]
  · simp [ifimInit, hxS]

end Step1Init

/-! ### 2. Algorithm 2, Step 2: Parallel Active Update -/

section Step2Update

/-- **Algorithm 2, Step 2 & Section 3.2.1 (Synchronous Parallel Update Step)**:
evaluates $\tilde{\varphi}(x) = T(\varphi)(x)$ simultaneously for all $x \in \mathrm{Active}$;
convergent nodes ($\tilde{\varphi}(x) = \varphi(x)$) move from $\mathrm{Active}$ into
$\mathrm{Source}$ and add their unvisited neighbors in $\Omega \setminus (\mathrm{Active} \cup
\mathrm{Source})$ to $\mathrm{Active}$, while non-convergent active nodes update
$\varphi(x) \leftarrow \tilde{\varphi}(x)$. -/
@[expose] def ifimUpdateStep {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) (it : IfimIterate d) :
    IfimIterate d :=
  let conv := it.active.filter (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ it.phi x = it.phi x)
  let stay := it.active \ conv
  let newlyActivated := (conv.biUnion (axialNeighbors Ω)) \ (it.active ∪ it.source)
  { phi := fun x ↦ if x ∈ it.active then gridGodunovOp Ω S₀ Δ F φ₀ it.phi x else it.phi x
    source := it.source ∪ conv
    active := stay ∪ newlyActivated }

@[simp] theorem ifimUpdateStep_eq {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) (it : IfimIterate d) :
    ifimUpdateStep Ω S₀ Δ F φ₀ it =
      let conv := it.active.filter (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ it.phi x = it.phi x)
      let stay := it.active \ conv
      let newlyActivated := (conv.biUnion (axialNeighbors Ω)) \ (it.active ∪ it.source)
      { phi := fun x ↦ if x ∈ it.active then gridGodunovOp Ω S₀ Δ F φ₀ it.phi x else it.phi x
        source := it.source ∪ conv
        active := stay ∪ newlyActivated } := rfl

/-- `n`-step iteration of `ifimUpdateStep`. -/
@[expose] def ifimUpdateRun {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) : ℕ → IfimIterate d → IfimIterate d
  | 0, it => it
  | n + 1, it => ifimUpdateRun Ω S₀ Δ F φ₀ n (ifimUpdateStep Ω S₀ Δ F φ₀ it)

@[simp] theorem ifimUpdateRun_zero {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) (it : IfimIterate d) :
    ifimUpdateRun Ω S₀ Δ F φ₀ 0 it = it := rfl

@[simp] theorem ifimUpdateRun_succ {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) (n : ℕ) (it : IfimIterate d) :
    ifimUpdateRun Ω S₀ Δ F φ₀ (n + 1) it =
      ifimUpdateRun Ω S₀ Δ F φ₀ n (ifimUpdateStep Ω S₀ Δ F φ₀ it) := rfl

theorem ifimUpdateRun_succ_right {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) (n : ℕ) (it : IfimIterate d) :
    ifimUpdateRun Ω S₀ Δ F φ₀ (n + 1) it =
      ifimUpdateStep Ω S₀ Δ F φ₀ (ifimUpdateRun Ω S₀ Δ F φ₀ n it) := by
  induction n generalizing it with
  | zero => rfl
  | succ n ih => rw [ifimUpdateRun_succ, ih, ← ifimUpdateRun_succ]

/-- `ifimUpdateStep` preserves disjointness of `source` and `active`. -/
theorem ifimUpdateStep_disjoint {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) {it : IfimIterate d}
    (hdisj : Disjoint it.source it.active) :
    Disjoint (ifimUpdateStep Ω S₀ Δ F φ₀ it).source (ifimUpdateStep Ω S₀ Δ F φ₀ it).active := by
  rw [ifimUpdateStep, Finset.disjoint_left]
  intro x hxS hxA
  rcases Finset.mem_union.mp hxS with hxS₀ | hxConv
  · rcases Finset.mem_union.mp hxA with hxStay | hxNew
    · exact Finset.disjoint_left.mp hdisj hxS₀ (Finset.mem_sdiff.mp hxStay).1
    · exact (Finset.mem_sdiff.mp hxNew).2 (Finset.mem_union_right _ hxS₀)
  · rcases Finset.mem_union.mp hxA with hxStay | hxNew
    · exact (Finset.mem_sdiff.mp hxStay).2 hxConv
    · exact (Finset.mem_sdiff.mp hxNew).2
        (Finset.mem_union_left _ (Finset.mem_filter.mp hxConv).1)

/-- `ifimUpdateStep` keeps `source ∪ active ⊆ Ω`. -/
theorem ifimUpdateStep_subset {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) {it : IfimIterate d}
    (hsub : it.source ∪ it.active ⊆ Ω) :
    (ifimUpdateStep Ω S₀ Δ F φ₀ it).source ∪ (ifimUpdateStep Ω S₀ Δ F φ₀ it).active ⊆ Ω := by
  rw [ifimUpdateStep]
  intro x hx
  rcases Finset.mem_union.mp hx with hxS | hxA
  · rcases Finset.mem_union.mp hxS with hxS₀ | hxConv
    · exact hsub (Finset.mem_union_left _ hxS₀)
    · exact hsub (Finset.mem_union_right _ (Finset.mem_filter.mp hxConv).1)
  · rcases Finset.mem_union.mp hxA with hxStay | hxNew
    · exact hsub (Finset.mem_union_right _ (Finset.mem_sdiff.mp hxStay).1)
    · obtain ⟨hxU, -⟩ := Finset.mem_sdiff.mp hxNew
      obtain ⟨y, -, hxy⟩ := Finset.mem_biUnion.mp hxU
      exact (mem_axialNeighbors_iff.mp hxy).1

/-- Along any discrete supersolution, `ifimUpdateStep` decreases `phi` monotonically pointwise on
`Ω`. -/
theorem ifimUpdateStep_le {d : ℕ} {Ω S₀ : Finset (GridCoord d)} {Δ : Fin d → ℝ}
    {F : GridCoord d → ℝ} {φ₀ : GridCoord d → WithTop ℝ} {it : IfimIterate d}
    (hsup : IsGridGodunovSupersolution Ω S₀ Δ F φ₀ it.phi) (x : GridCoord d) (hxΩ : x ∈ Ω) :
    (ifimUpdateStep Ω S₀ Δ F φ₀ it).phi x ≤ it.phi x := by
  rw [ifimUpdateStep]
  dsimp only
  split_ifs with hxA
  · exact hsup.2 x hxΩ
  · exact le_rfl

/-- `ifimUpdateStep` preserves the discrete Godunov supersolution property on `Ω`. -/
theorem ifimUpdateStep_supersolution {d : ℕ} {Ω S₀ : Finset (GridCoord d)} {Δ : Fin d → ℝ}
    {F : GridCoord d → ℝ} {φ₀ : GridCoord d → WithTop ℝ} {it : IfimIterate d}
    (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    (hsup : IsGridGodunovSupersolution Ω S₀ Δ F φ₀ it.phi) :
    IsGridGodunovSupersolution Ω S₀ Δ F φ₀ (ifimUpdateStep Ω S₀ Δ F φ₀ it).phi := by
  refine ⟨fun x hxS ↦ ?_, fun x hxΩ ↦ ?_⟩
  · rw [ifimUpdateStep]; dsimp only
    split_ifs with hxA
    · exact gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ it.phi hxS
    · exact hsup.1 x hxS
  · have hstep1 : gridGodunovOp Ω S₀ Δ F φ₀ (ifimUpdateStep Ω S₀ Δ F φ₀ it).phi x ≤
        gridGodunovOp Ω S₀ Δ F φ₀ it.phi x :=
      gridGodunovOp_mono hΔ hF φ₀ (ifimUpdateStep_le hsup) x hxΩ
    rw [ifimUpdateStep]; dsimp only
    split_ifs with hxA
    · exact hstep1
    · exact le_trans hstep1 (hsup.2 x hxΩ)

/-- Any finite number of `ifimUpdateStep` iterations preserves the discrete supersolution
property on `Ω`. -/
theorem ifimUpdateRun_supersolution {d : ℕ} {Ω S₀ : Finset (GridCoord d)} {Δ : Fin d → ℝ}
    {F : GridCoord d → ℝ} {φ₀ : GridCoord d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    (n : ℕ) {it : IfimIterate d}
    (hsup : IsGridGodunovSupersolution Ω S₀ Δ F φ₀ it.phi) :
    IsGridGodunovSupersolution Ω S₀ Δ F φ₀ (ifimUpdateRun Ω S₀ Δ F φ₀ n it).phi := by
  induction n generalizing it with
  | zero => exact hsup
  | succ n ih => exact ih (ifimUpdateStep_supersolution hΔ hF hsup)

/-- **Single-pass optimality criterion (Example 1 / Fig. 13)**: when Step 2 terminates with
$\mathrm{Active} = \emptyset$, $\mathrm{Source} \cup \mathrm{Active} = \Omega$, and every
node in $\mathrm{Source}$ remains a local fixed point, $\varphi$ is already a global discrete
Godunov fixed point on $\Omega$ (so no Remedy step is needed). -/
theorem isGridGodunovFixedPoint_of_active_empty_and_source_fixed {d : ℕ}
    {Ω S₀ : Finset (GridCoord d)} {Δ : Fin d → ℝ} {F : GridCoord d → ℝ}
    {φ₀ : GridCoord d → WithTop ℝ} {it : IfimIterate d}
    (hactive : it.active = ∅) (hcover : it.source ∪ it.active = Ω)
    (hsource : ∀ x ∈ it.source, gridGodunovOp Ω S₀ Δ F φ₀ it.phi x = it.phi x) :
    IsGridGodunovFixedPoint Ω S₀ Δ F φ₀ it.phi := by
  intro x hxΩ
  rw [← hcover, hactive, Finset.union_empty] at hxΩ
  exact hsource x hxΩ

end Step2Update

/-! ### 3. Algorithm 2, Step 3: Parallel Remedy Step and Global Convergence -/

section Step3Remedy

/-- Current grid field and `Remedy` set during Step 3 of Algorithm 2. -/
structure RemedyIterate (d : ℕ) where
  /-- Current arrival-time values $\varphi(x) \in \mathbb{R} \cup \{+\infty\}$. -/
  phi : GridCoord d → WithTop ℝ
  /-- Set of free grid nodes scheduled for error correction. -/
  remedy : Finset (GridCoord d)

/-- **Algorithm 2, Step 3 initialization**: evaluates $\tilde{\varphi}(x) = T(\varphi)(x)$ at
all free grid points $x \in \Omega \setminus S_0$ and collects all nodes with
$\tilde{\varphi}(x) \neq \varphi(x)$ into `Remedy`. -/
@[expose] def ifimRemedyInit {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ φ : GridCoord d → WithTop ℝ) : RemedyIterate d where
  phi := φ
  remedy := (Ω \ S₀).filter (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ φ x ≠ φ x)

@[simp] theorem ifimRemedyInit_eq {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ φ : GridCoord d → WithTop ℝ) :
    ifimRemedyInit Ω S₀ Δ F φ₀ φ =
      { phi := φ
        remedy := (Ω \ S₀).filter (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ φ x ≠ φ x) } := rfl

/-- **Algorithm 2, Step 3 & Section 3.2.2 (Synchronous Parallel Remedy Step)**:
evaluates $\tilde{\varphi}(x) = T(\varphi)(x)$ for $x \in \mathrm{Remedy}$; nodes with
$\tilde{\varphi}(x) < \varphi(x)$ update $\varphi(x) \leftarrow \tilde{\varphi}(x)$ and place
themselves together with their free axial neighbors in $\Omega \setminus S_0$ into the next
$\mathrm{Remedy}$ set, while non-decreasing nodes are removed from $\mathrm{Remedy}$. -/
def ifimRemedyStep {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) (it : RemedyIterate d) :
    RemedyIterate d :=
  let dec := it.remedy.filter (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ it.phi x < it.phi x)
  { phi := fun x ↦ if x ∈ dec then gridGodunovOp Ω S₀ Δ F φ₀ it.phi x else it.phi x
    remedy := (dec ∪ dec.biUnion (axialNeighbors Ω)) \ S₀ }

/-- `n`-step iteration of `ifimRemedyStep`. -/
def ifimRemedyRun {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) :
    ℕ → RemedyIterate d → RemedyIterate d
  | 0, it => it
  | n + 1, it => ifimRemedyRun Ω S₀ Δ F φ₀ n (ifimRemedyStep Ω S₀ Δ F φ₀ it)

/-- Invariant maintained throughout Step 3: `it.phi` is a discrete Godunov supersolution on `Ω`,
`it.remedy ⊆ Ω \ S₀`, and every node in `Ω \ it.remedy` already satisfies the discrete Godunov
fixed-point equation. -/
def IsRemedyInvariant {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) (it : RemedyIterate d) : Prop :=
  IsGridGodunovSupersolution Ω S₀ Δ F φ₀ it.phi ∧
    it.remedy ⊆ Ω \ S₀ ∧
    ∀ y ∈ Ω, y ∉ it.remedy → gridGodunovOp Ω S₀ Δ F φ₀ it.phi y = it.phi y

/-- `ifimRemedyInit` establishes `IsRemedyInvariant` for any discrete supersolution `φ` (such as
the output of Step 2). -/
theorem ifimRemedyInit_invariant {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ φ : GridCoord d → WithTop ℝ)
    (hsup : IsGridGodunovSupersolution Ω S₀ Δ F φ₀ φ) :
    IsRemedyInvariant Ω S₀ Δ F φ₀ (ifimRemedyInit Ω S₀ Δ F φ₀ φ) := by
  refine ⟨hsup, Finset.filter_subset _ _, fun y hyΩ hyR ↦ ?_⟩
  by_cases hyS : y ∈ S₀
  · rw [ifimRemedyInit]; dsimp only
    rw [gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ φ hyS, hsup.1 y hyS]
  · rw [ifimRemedyInit, Finset.mem_filter, Finset.mem_sdiff] at hyR
    push Not at hyR
    exact hyR ⟨hyΩ, hyS⟩

/-- Every `ifimRemedyStep` decreases `phi` monotonically on `Ω`. -/
theorem ifimRemedyStep_le {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ : GridCoord d → WithTop ℝ) (it : RemedyIterate d)
    (x : GridCoord d) :
    (ifimRemedyStep Ω S₀ Δ F φ₀ it).phi x ≤ it.phi x := by
  rw [ifimRemedyStep]; dsimp only
  split_ifs with hdec
  · exact (Finset.mem_filter.mp hdec).2.le
  · exact le_rfl

/-- `ifimRemedyStep` preserves `IsRemedyInvariant`. -/
theorem ifimRemedyStep_invariant {d : ℕ} {Ω S₀ : Finset (GridCoord d)} {Δ : Fin d → ℝ}
    {F : GridCoord d → ℝ} {φ₀ : GridCoord d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    {it : RemedyIterate d} (hinv : IsRemedyInvariant Ω S₀ Δ F φ₀ it) :
    IsRemedyInvariant Ω S₀ Δ F φ₀ (ifimRemedyStep Ω S₀ Δ F φ₀ it) := by
  rcases hinv with ⟨hsup, hsub, hfix_out⟩
  set dec := it.remedy.filter (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ it.phi x < it.phi x)
  have hdec_sub : dec ⊆ Ω \ S₀ := Finset.Subset.trans (Finset.filter_subset _ _) hsub
  refine ⟨⟨fun x hxS ↦ ?_, fun x hxΩ ↦ ?_⟩, ?_, fun y hyΩ hyR ↦ ?_⟩
  · rw [ifimRemedyStep]; dsimp only
    have hx_not_dec : x ∉ dec := fun h ↦ (Finset.mem_sdiff.mp (hdec_sub h)).2 hxS
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hx_not_dec), hsup.1 x hxS]
  · have hmono : gridGodunovOp Ω S₀ Δ F φ₀ (ifimRemedyStep Ω S₀ Δ F φ₀ it).phi x ≤
        gridGodunovOp Ω S₀ Δ F φ₀ it.phi x :=
      gridGodunovOp_mono hΔ hF φ₀ (fun z _ ↦ ifimRemedyStep_le Ω S₀ Δ F φ₀ it z) x hxΩ
    rw [ifimRemedyStep]; dsimp only
    split_ifs with hx_dec
    · exact hmono
    · exact le_trans hmono (hsup.2 x hxΩ)
  · intro x hx
    obtain ⟨hxU, hxS⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨?_, hxS⟩
    rcases Finset.mem_union.mp hxU with hxD | hxN
    · exact (Finset.mem_sdiff.mp (hdec_sub hxD)).1
    · obtain ⟨z, -, hzx⟩ := Finset.mem_biUnion.mp hxN
      exact (mem_axialNeighbors_iff.mp hzx).1
  · by_cases hyS : y ∈ S₀
    · rw [gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ _ hyS, ifimRemedyStep]; dsimp only
      have hy_not_dec : y ∉ dec := fun h ↦ (Finset.mem_sdiff.mp (hdec_sub h)).2 hyS
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy_not_dec), hsup.1 y hyS]
    · rw [ifimRemedyStep, Finset.mem_sdiff, Finset.mem_union] at hyR
      push Not at hyR
      have hy_not_dec : y ∉ dec := fun h ↦ hyS (hyR (Or.inl h))
      have hy_not_nbr : y ∉ dec.biUnion (axialNeighbors Ω) := fun h ↦ hyS (hyR (Or.inr h))
      have hy_fixed_prev : gridGodunovOp Ω S₀ Δ F φ₀ it.phi y = it.phi y := by
        by_cases hy_rem : y ∈ it.remedy
        · have hnot_lt : ¬ (gridGodunovOp Ω S₀ Δ F φ₀ it.phi y < it.phi y) := fun hlt ↦
            hy_not_dec (Finset.mem_filter.mpr ⟨hy_rem, hlt⟩)
          exact le_antisymm (hsup.2 y hyΩ) (not_lt.mp hnot_lt)
        · exact hfix_out y hyΩ hy_rem
      have hy_eq : (ifimRemedyStep Ω S₀ Δ F φ₀ it).phi y = it.phi y := by
        rw [ifimRemedyStep]; dsimp only
        exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy_not_dec)
      have hupwind_eq :
          gridGodunovOp Ω S₀ Δ F φ₀ (ifimRemedyStep Ω S₀ Δ F φ₀ it).phi y =
            gridGodunovOp Ω S₀ Δ F φ₀ it.phi y := by
        rw [gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ _ hyΩ hyS,
          gridGodunovOp_of_mem_free Ω S₀ Δ F φ₀ _ hyΩ hyS]
        congr 1; ext ν
        rw [axialNeighborMin_def, axialNeighborMin_def]
        have heval : ∀ w : GridCoord d, AreAxialNeighbors y w →
            gridEval Ω (ifimRemedyStep Ω S₀ Δ F φ₀ it).phi w = gridEval Ω it.phi w := by
          intro w hyw
          rw [gridEval_def, gridEval_def]
          split_ifs with hwΩ
          · rw [ifimRemedyStep]; dsimp only
            have hw_not_dec : w ∉ dec := fun hwD ↦
              hy_not_nbr (Finset.mem_biUnion.mpr
                ⟨w, hwD, mem_axialNeighbors_iff.mpr ⟨hyΩ, areAxialNeighbors_symm hyw⟩⟩)
            rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw_not_dec)]
          · rfl
        rw [heval (y - Pi.single ν 1) ⟨ν, Or.inl rfl⟩, heval (y + Pi.single ν 1) ⟨ν, Or.inr rfl⟩]
      rw [hupwind_eq, hy_fixed_prev, hy_eq]

/-- Any finite number of `ifimRemedyStep` iterations preserves `IsRemedyInvariant`. -/
theorem ifimRemedyRun_invariant {d : ℕ} {Ω S₀ : Finset (GridCoord d)} {Δ : Fin d → ℝ}
    {F : GridCoord d → ℝ} {φ₀ : GridCoord d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    (n : ℕ) {it : RemedyIterate d} (hinv : IsRemedyInvariant Ω S₀ Δ F φ₀ it) :
    IsRemedyInvariant Ω S₀ Δ F φ₀ (ifimRemedyRun Ω S₀ Δ F φ₀ n it) := by
  induction n generalizing it with
  | zero => exact hinv
  | succ n ih => exact ih (ifimRemedyStep_invariant hΔ hF hinv)

/-- Whenever `it.remedy = ∅` under `IsRemedyInvariant`, `it.phi` is a global discrete Godunov
fixed point on `Ω`. -/
theorem isGridGodunovFixedPoint_of_remedy_empty {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} {φ₀ : GridCoord d → WithTop ℝ} {it : RemedyIterate d}
    (hinv : IsRemedyInvariant Ω S₀ Δ F φ₀ it) (hempty : it.remedy = ∅) :
    IsGridGodunovFixedPoint Ω S₀ Δ F φ₀ it.phi := by
  intro x hxΩ
  refine hinv.2.2 x hxΩ ?_
  rw [hempty]
  exact Finset.notMem_empty x

private def wavefrontSettled {d : ℕ} (Ω S₀ : Finset (GridCoord d)) (Δ : Fin d → ℝ)
    (F : GridCoord d → ℝ) (φ₀ φ : GridCoord d → WithTop ℝ) : Finset (GridCoord d) :=
  Ω.filter (fun y ↦
    gridGodunovOp Ω S₀ Δ F φ₀ φ y = φ y ∧
      ∀ z ∈ Ω \ S₀, gridGodunovOp Ω S₀ Δ F φ₀ φ z < φ z →
        φ y ≤ gridGodunovOp Ω S₀ Δ F φ₀ φ z)

private lemma card_wavefrontSettled_lt_of_remedy_nonempty {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} {φ₀ : GridCoord d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    {it : RemedyIterate d} (hinv : IsRemedyInvariant Ω S₀ Δ F φ₀ it)
    (hne : (ifimRemedyStep Ω S₀ Δ F φ₀ it).remedy.Nonempty) :
    (wavefrontSettled Ω S₀ Δ F φ₀ it.phi).card <
      (wavefrontSettled Ω S₀ Δ F φ₀ (ifimRemedyStep Ω S₀ Δ F φ₀ it).phi).card := by
  set dec := it.remedy.filter (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ it.phi x < it.phi x)
  have hdec_ne : dec.Nonempty := by
    by_contra hdec_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hdec_empty
    rw [ifimRemedyStep] at hne
    dsimp only at hne
    change ((dec ∪ dec.biUnion (axialNeighbors Ω)) \ S₀).Nonempty at hne
    rw [hdec_empty] at hne
    simp at hne
  obtain ⟨x₀, hx₀_dec, hx₀_min⟩ :=
    Finset.exists_min_image dec (fun z ↦ gridGodunovOp Ω S₀ Δ F φ₀ it.phi z) hdec_ne
  have hx₀_rem : x₀ ∈ it.remedy := (Finset.mem_filter.mp hx₀_dec).1
  have hx₀_lt : gridGodunovOp Ω S₀ Δ F φ₀ it.phi x₀ < it.phi x₀ :=
    (Finset.mem_filter.mp hx₀_dec).2
  have hx₀Ω : x₀ ∈ Ω := (Finset.mem_sdiff.mp (hinv.2.1 hx₀_rem)).1
  have hx₀S : x₀ ∉ S₀ := (Finset.mem_sdiff.mp (hinv.2.1 hx₀_rem)).2
  have hmin_all : ∀ z ∈ Ω, z ∉ S₀ → gridGodunovOp Ω S₀ Δ F φ₀ it.phi z < it.phi z →
      gridGodunovOp Ω S₀ Δ F φ₀ it.phi x₀ ≤ gridGodunovOp Ω S₀ Δ F φ₀ it.phi z := by
    intro z hzΩ hzS hz_lt
    have hz_rem : z ∈ it.remedy := by
      by_contra hz_not_rem
      have heq := hinv.2.2 z hzΩ hz_not_rem
      rw [heq] at hz_lt
      exact lt_irrefl _ hz_lt
    exact hx₀_min z (Finset.mem_filter.mpr ⟨hz_rem, hz_lt⟩)
  set it' := ifimRemedyStep Ω S₀ Δ F φ₀ it
  have hdec_ge : ∀ y ∈ Ω, gridGodunovOp Ω S₀ Δ F φ₀ it.phi y < it.phi y →
      gridGodunovOp Ω S₀ Δ F φ₀ it.phi x₀ ≤ it'.phi y := by
    intro y hyΩ hy_lt
    by_cases hyS : y ∈ S₀
    · have heq := (gridGodunovOp_of_mem_boundary Ω S₀ Δ F φ₀ it.phi hyS).trans
        (hinv.1.1 y hyS).symm
      rw [heq] at hy_lt
      exact absurd hy_lt (lt_irrefl _)
    · have hy_rem : y ∈ it.remedy := by
        by_contra hy_not_rem
        have heq := hinv.2.2 y hyΩ hy_not_rem
        rw [heq] at hy_lt
        exact lt_irrefl _ hy_lt
      have hy_dec : y ∈ dec := Finset.mem_filter.mpr ⟨hy_rem, hy_lt⟩
      have hy_eq : it'.phi y = gridGodunovOp Ω S₀ Δ F φ₀ it.phi y := by
        dsimp [it']; rw [ifimRemedyStep]; dsimp only
        exact ite_eq_left_iff.mpr (fun hn ↦ absurd hy_dec hn)
      rw [hy_eq]
      exact hx₀_min y hy_dec
  have hx₀_set : it'.phi x₀ = gridGodunovOp Ω S₀ Δ F φ₀ it.phi x₀ := by
    dsimp [it']; rw [ifimRemedyStep]; dsimp only
    exact ite_eq_left_iff.mpr (fun hn ↦ absurd hx₀_dec hn)
  obtain ⟨hkeep_fix, hx₀_fix'⟩ := wavefront_lock_of_supersolution_step hΔ hF hinv.1
    hx₀Ω hx₀S hx₀_lt hmin_all
    (fun y _ hfix ↦ by
      dsimp [it']; rw [ifimRemedyStep]; dsimp only
      have hy_not_dec : y ∉ dec := fun hyD ↦ by
        have hlt := (Finset.mem_filter.mp hyD).2
        rw [hfix] at hlt
        exact lt_irrefl _ hlt
      exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy_not_dec))
    hdec_ge hx₀_set
  have hM_le_next : ∀ z ∈ Ω \ S₀, gridGodunovOp Ω S₀ Δ F φ₀ it'.phi z < it'.phi z →
      gridGodunovOp Ω S₀ Δ F φ₀ it.phi x₀ ≤ gridGodunovOp Ω S₀ Δ F φ₀ it'.phi z := by
    intro z hz hz_lt'
    obtain ⟨hzΩ, hzS⟩ := Finset.mem_sdiff.mp hz
    by_contra! hlt_M
    have hz_lt_top : gridGodunovOp Ω S₀ Δ F φ₀ it'.phi z < ⊤ :=
      lt_of_lt_of_le hz_lt' le_top
    obtain ⟨t', ht'⟩ : ∃ t' : ℝ, (t' : WithTop ℝ) = gridGodunovOp Ω S₀ Δ F φ₀ it'.phi z :=
      WithTop.ne_top_iff_exists.mp hz_lt_top.ne
    have ht'_lt_M : (t' : WithTop ℝ) < gridGodunovOp Ω S₀ Δ F φ₀ it.phi x₀ :=
      ht'.symm ▸ hlt_M
    have hgod_same : gridGodunovOp Ω S₀ Δ F φ₀ it.phi z = (t' : WithTop ℝ) := by
      refine gridGodunovOp_eq_of_upwind_agree_and_ge hΔ hF φ₀ it'.phi it.phi hzΩ hzS
        ht'.symm (fun w hw hlt_w ↦ ?_) (fun w hw hge_w ↦ ?_)
      · have hwΩ : w ∈ Ω := (mem_axialNeighbors_iff.mp hw).1
        have hw_not_dec : w ∉ dec := fun hwD ↦ by
          have hw_lt : gridGodunovOp Ω S₀ Δ F φ₀ it.phi w < it.phi w :=
            (Finset.mem_filter.mp hwD).2
          have hM_le_w : gridGodunovOp Ω S₀ Δ F φ₀ it.phi x₀ ≤ it'.phi w :=
            hdec_ge w hwΩ hw_lt
          exact not_lt_of_ge hM_le_w (lt_trans hlt_w ht'_lt_M)
        symm; dsimp [it']; rw [ifimRemedyStep]; dsimp only
        exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp hw_not_dec)
      · exact le_trans hge_w (ifimRemedyStep_le Ω S₀ Δ F φ₀ it w)
    rcases lt_or_eq_of_le (hinv.1.2 z hzΩ) with hlt | heq
    · have hM_le_prev := hmin_all z hzΩ hzS hlt
      rw [hgod_same] at hM_le_prev
      exact not_lt_of_ge hM_le_prev ht'_lt_M
    · have hle_M : it.phi z ≤ gridGodunovOp Ω S₀ Δ F φ₀ it.phi x₀ := by
        rw [← heq, hgod_same]; exact ht'_lt_M.le
      have hfix_next := hkeep_fix z hzΩ heq hle_M
      rw [hfix_next] at hz_lt'
      exact absurd hz_lt' (lt_irrefl _)
  refine Finset.card_lt_card ⟨fun y hy ↦ ?_, ?_⟩
  · obtain ⟨hyΩ, hy_fix, hy_bound⟩ := Finset.mem_filter.mp hy
    have hy_le_M : it.phi y ≤ gridGodunovOp Ω S₀ Δ F φ₀ it.phi x₀ :=
      hy_bound x₀ (Finset.mem_sdiff.mpr ⟨hx₀Ω, hx₀S⟩) hx₀_lt
    have hy_eq' : it'.phi y = it.phi y := by
      dsimp [it']; rw [ifimRemedyStep]; dsimp only
      have hy_nd : y ∉ dec := fun h ↦ by
        have hlt := (Finset.mem_filter.mp h).2
        rw [hy_fix] at hlt
        exact lt_irrefl _ hlt
      exact ite_eq_right_iff.mpr (fun hp ↦ absurd hp hy_nd)
    refine Finset.mem_filter.mpr ⟨hyΩ, hkeep_fix y hyΩ hy_fix hy_le_M, fun z hz hz_lt' ↦ ?_⟩
    rw [hy_eq']
    exact le_trans hy_le_M (hM_le_next z hz hz_lt')
  · intro hsub_rev
    have hx₀_in' : x₀ ∈ wavefrontSettled Ω S₀ Δ F φ₀ it'.phi := by
      refine Finset.mem_filter.mpr ⟨hx₀Ω, hx₀_fix', fun z hz hz_lt' ↦ ?_⟩
      rw [hx₀_set]
      exact hM_le_next z hz hz_lt'
    have hx₀_in := hsub_rev hx₀_in'
    obtain ⟨-, hx₀_fix_prev, -⟩ := Finset.mem_filter.mp hx₀_in
    rw [hx₀_fix_prev] at hx₀_lt
    exact lt_irrefl _ hx₀_lt

private lemma ifimRemedyStep_remedy_eq_empty_of_empty {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} {φ₀ : GridCoord d → WithTop ℝ} {it : RemedyIterate d}
    (hempty : it.remedy = ∅) :
    (ifimRemedyStep Ω S₀ Δ F φ₀ it).remedy = ∅ := by
  rw [ifimRemedyStep]; dsimp only
  have hdec_e : it.remedy.filter
      (fun x ↦ gridGodunovOp Ω S₀ Δ F φ₀ it.phi x < it.phi x) = ∅ := by
    rw [hempty]; exact Finset.filter_empty _
  change ((_ ∪ _) \ S₀) = ∅
  rw [hdec_e]; simp

private lemma ifimRemedyRun_remedy_eq_empty_of_empty {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} {φ₀ : GridCoord d → WithTop ℝ} :
    ∀ (m : ℕ) {_it : RemedyIterate d}, _it.remedy = ∅ →
      (ifimRemedyRun Ω S₀ Δ F φ₀ m _it).remedy = ∅
  | 0, _, hempty => hempty
  | m + 1, _, hempty =>
    ifimRemedyRun_remedy_eq_empty_of_empty m (ifimRemedyStep_remedy_eq_empty_of_empty hempty)

private lemma ifimRemedyRun_remedy_eq_empty_aux {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} {φ₀ : GridCoord d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x) :
    ∀ (k : ℕ) (it : RemedyIterate d),
      IsRemedyInvariant Ω S₀ Δ F φ₀ it →
      Ω.card - (wavefrontSettled Ω S₀ Δ F φ₀ it.phi).card ≤ k →
      (ifimRemedyRun Ω S₀ Δ F φ₀ (k + 1) it).remedy = ∅ := by
  intro k
  induction k with
  | zero =>
    intro it hinv hslack
    rw [ifimRemedyRun, ifimRemedyRun]
    by_contra hne_eq
    have hne : (ifimRemedyStep Ω S₀ Δ F φ₀ it).remedy.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hne_eq
    have hlt := card_wavefrontSettled_lt_of_remedy_nonempty hΔ hF hinv hne
    have hle : (wavefrontSettled Ω S₀ Δ F φ₀ (ifimRemedyStep Ω S₀ Δ F φ₀ it).phi).card ≤ Ω.card :=
      Finset.card_filter_le _ _
    omega
  | succ k ih =>
    intro it hinv hslack
    rw [ifimRemedyRun]
    by_cases hempty : (ifimRemedyStep Ω S₀ Δ F φ₀ it).remedy = ∅
    · exact ifimRemedyRun_remedy_eq_empty_of_empty (k + 1) hempty
    · have hne : (ifimRemedyStep Ω S₀ Δ F φ₀ it).remedy.Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hempty
      have hlt := card_wavefrontSettled_lt_of_remedy_nonempty hΔ hF hinv hne
      have hle : (wavefrontSettled Ω S₀ Δ F φ₀ (ifimRemedyStep Ω S₀ Δ F φ₀ it).phi).card ≤ Ω.card :=
        Finset.card_filter_le _ _
      exact ih (ifimRemedyStep Ω S₀ Δ F φ₀ it) (ifimRemedyStep_invariant hΔ hF hinv) (by omega)

/-- **Finite-step termination of Algorithm 2, Step 3**: starting from any discrete Godunov
supersolution `φ` on a finite grid `Ω` (in particular, the output of Step 2), at most
`Ω.card + 1` synchronous iterations of `ifimRemedyStep` empty the `Remedy` set. -/
theorem ifimRemedyRun_remedy_eq_empty {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} {φ₀ φ : GridCoord d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    (hsup : IsGridGodunovSupersolution Ω S₀ Δ F φ₀ φ) :
    (ifimRemedyRun Ω S₀ Δ F φ₀ (Ω.card + 1) (ifimRemedyInit Ω S₀ Δ F φ₀ φ)).remedy = ∅ :=
  ifimRemedyRun_remedy_eq_empty_aux hΔ hF Ω.card (ifimRemedyInit Ω S₀ Δ F φ₀ φ)
    (ifimRemedyInit_invariant Ω S₀ Δ F φ₀ φ hsup) (Nat.sub_le _ _)

/-- **Global discrete Godunov fixed-point convergence of Algorithm 2**: after `Ω.card + 1`
iterations of Step 3 starting from any discrete supersolution `φ` (such as the output of
Step 2), the resulting field satisfies `IsGridGodunovFixedPoint Ω S₀ Δ F φ₀`. -/
theorem ifimRemedyRun_isFixedPoint {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} {φ₀ φ : GridCoord d → WithTop ℝ}
    (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    (hsup : IsGridGodunovSupersolution Ω S₀ Δ F φ₀ φ) :
    IsGridGodunovFixedPoint Ω S₀ Δ F φ₀
      (ifimRemedyRun Ω S₀ Δ F φ₀ (Ω.card + 1) (ifimRemedyInit Ω S₀ Δ F φ₀ φ)).phi :=
  isGridGodunovFixedPoint_of_remedy_empty
    (ifimRemedyRun_invariant hΔ hF (Ω.card + 1) (ifimRemedyInit_invariant Ω S₀ Δ F φ₀ φ hsup))
    (ifimRemedyRun_remedy_eq_empty hΔ hF hsup)

/-- **End-to-end exactness of iFIM (Steps 1–3)**: for any number $n$ of Step 2 updates followed
by $|\Omega| + 1$ Step 3 remedy iterations, the resulting field coincides identically on $\Omega$
with the unique discrete Godunov Eikonal solution $\varphi^*$. -/
theorem ifim_endToEnd_eq_unique_fixedPoint {d : ℕ} {Ω S₀ : Finset (GridCoord d)}
    {Δ : Fin d → ℝ} {F : GridCoord d → ℝ} {φ₀ φ_star : GridCoord d → WithTop ℝ}
    (hS : S₀ ⊆ Ω) (hΔ : ∀ ν, 0 < Δ ν) (hF : ∀ x ∈ Ω, x ∉ S₀ → 0 < F x)
    (hstar : IsGridGodunovFixedPoint Ω S₀ Δ F φ₀ φ_star) (n : ℕ) :
    let afterStep2 := ifimUpdateRun Ω S₀ Δ F φ₀ n (ifimInit Ω S₀ φ₀)
    let afterStep3 := ifimRemedyRun Ω S₀ Δ F φ₀ (Ω.card + 1)
      (ifimRemedyInit Ω S₀ Δ F φ₀ afterStep2.phi)
    ∀ x ∈ Ω, afterStep3.phi x = φ_star x := by
  dsimp only
  have hsup1 := ifimInit_supersolution (Ω := Ω) (S₀ := S₀) Δ F φ₀
  have hsup2 := ifimUpdateRun_supersolution hΔ hF n hsup1
  have hfix3 := ifimRemedyRun_isFixedPoint hΔ hF hsup2
  exact eq_of_isGridGodunovFixedPoint hS hΔ hF hfix3 hstar

end Step3Remedy

end Papers.arxiv_2106_15869

end
end
