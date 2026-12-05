module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Zeifang, Jochen Schuetz,
   "Two-derivative deferred correction time discretization for the discontinuous Galerkin
   method", arXiv:2109.04804 (v1), https://arxiv.org/abs/2109.04804, DOI:
   https://doi.org/10.1016/j.jcp.2022.111353. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.NodalAdvection
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.SpectralElement
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# 2D Gauss–Legendre DGSEM Operators for First and Second Time Derivatives

Formalization of Section 3.1 (`MD-DGSEM.tex`) of Zeifang and Schuetz (`arXiv:2109.04804v1`):

* **2D DGSEM degrees of freedom and conforming quadrilateral mesh**: `ElemDof N m`,
  `GlobalDof nE N m`, `CurvilinearQuadMesh2D`, and the concrete periodic rectangular Cartesian
  mesh `cartesianQuadMesh2D`.
* **Global Lax–Friedrichs numerical fluxes**: `dgsemLaxFriedrichs` and linearized
  `dgsemLinearizedFlux`, with normal-flip conservation `f*(wL, wR, n) + f*(wR, wL, -n) = 0` and
  consistency `f*(w, w, n) = F(w) · n`.
* **Discrete first- and second-derivative operators**: `dgsemR1` (`R^(1)_h`) and `dgsemR2`
  (`R^(2)_h`) built directly on `SummationByParts.glRefNodes`, `SummationByParts.glRefWeights`,
  `DiscontinuousGalerkin.scaledLagrange`, and the corrected `DiscontinuousGalerkin.collocDiffMatrix`
  (`-(ω_j / ω_i) ℓ'_i(ξ_j)`).
* **Weak-to-strong characterizations and free-stream preservation**: exact `↔` equivalences with
  the Gauss–Legendre collocated weak forms `dgsemWeakResidual` and `dgsemWeakResidual2`, and exact
  free-stream annihilation of spatially constant states on `cartesianQuadMesh2D`.
* **Exact Fréchet derivative structural identities**:
  `fderiv ℝ (dgsemR2 ... w) σ = fderiv ℝ dgsemR1 w` (`∂R^(2)_h/∂σ = ∂R^(1)_h/∂w`), and
  `fderiv ℝ (fun u ↦ dgsemR2 ... u σ) w = 0` for linear fluxes (`∂R^(2)_h/∂w = 0`).

## Main declarations

* `Papers.arxiv_2109_04804.ElemDof`, `Papers.arxiv_2109_04804.GlobalDof`,
  `Papers.arxiv_2109_04804.nodeState`, `Papers.arxiv_2109_04804.CurvilinearQuadMesh2D`,
  `Papers.arxiv_2109_04804.cartesianQuadMesh2D`.
* `Papers.arxiv_2109_04804.faceLeftState`, `Papers.arxiv_2109_04804.faceRightState`,
  `Papers.arxiv_2109_04804.dgsemLaxFriedrichs`,
  `Papers.arxiv_2109_04804.dgsemLinearizedFlux`,
  `Papers.arxiv_2109_04804.dgsemLaxFriedrichs_conservative`,
  `Papers.arxiv_2109_04804.dgsemLaxFriedrichs_consistent`.
* `Papers.arxiv_2109_04804.contraFlux`, `Papers.arxiv_2109_04804.contraLinearizedFlux`,
  `Papers.arxiv_2109_04804.dgsemLinearizedOp`, `Papers.arxiv_2109_04804.dgsemR1`,
  `Papers.arxiv_2109_04804.dgsemR2`.
* `Papers.arxiv_2109_04804.dgsemWeakResidual`, `Papers.arxiv_2109_04804.dgsemWeakResidual2`,
  `Papers.arxiv_2109_04804.dgsemWeakResidual_dgsemR1_eq_zero`,
  `Papers.arxiv_2109_04804.eq_dgsemR1_iff_forall_dgsemWeakResidual_eq_zero`,
  `Papers.arxiv_2109_04804.eq_dgsemR2_iff_forall_dgsemWeakResidual2_eq_zero`,
  `Papers.arxiv_2109_04804.dgsemR1_cartesian_const_eq_zero`.
* `Papers.arxiv_2109_04804.hasFDerivAt_dgsemR1`,
  `Papers.arxiv_2109_04804.fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1`,
  `Papers.arxiv_2109_04804.fderiv_dgsemR2_w_eq_zero_of_linear`.

## Source correspondence

* `MD-DGSEM.tex` (Section 3.1, `arXiv:2109.04804v1`):
  - `\label{eq:weakform}`, `\label{eq:DGSEM_wt}` (`MD-DGSEM.tex:7–44`):
    `dgsemWeakResidual`, `dgsemR1`, `dgsemWeakResidual_dgsemR1_eq_zero`,
    `eq_dgsemR1_iff_forall_dgsemWeakResidual_eq_zero`, `dgsemR1_cartesian_const_eq_zero`.
  - `\label{eq:Riemann}` (`MD-DGSEM.tex:48–53`) and linearized flux (`MD-DGSEM.tex:86–88`):
    `dgsemLaxFriedrichs`, `dgsemLinearizedFlux`, `dgsemLaxFriedrichs_conservative`,
    `dgsemLaxFriedrichs_consistent`.
  - `\label{eq:Sigma}`, `\label{eq:DGSEM_wtt}` (`MD-DGSEM.tex:66–84`):
    `dgsemWeakResidual2`, `dgsemR2`, `eq_dgsemR2_iff_forall_dgsemWeakResidual2_eq_zero`.
  - Structural Jacobian remarks (`MD-DGSEM.tex:116–118`):
    `fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1`, `fderiv_dgsemR2_w_eq_zero_of_linear`.

## Formalization Notes

* `MD-DGSEM.tex:42`: prints `\hat{D}_{ij} := -(\omega_i / \omega_j) \ell'_i(\xi_j)` instead of
  `-(\omega_j / \omega_i) \ell'_i(\xi_j)`; repaired via `collocDiffMatrix`, with counterexample
  `erratum_literal_colloc_breaks_freestream` in `Errata.lean`.
* `MD-DGSEM.tex:51,87`: places `\cdot \vec{n}` outside `+\lambda(w^L - w^R)`; repaired in
  `dgsemLaxFriedrichs` and `dgsemLinearizedFlux`, with counterexample
  `erratum_literal_laxFriedrichs_not_conservative` in `Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2109_04804

open scoped BigOperators
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

/-! ### Degrees of freedom and 2D curvilinear quadrilateral mesh -/

/-- Element-local nodal index `(i, j, c)` for polynomial degree `N` and `m` state components. -/
abbrev ElemDof (N m : ℕ) : Type := Fin (N + 1) × Fin (N + 1) × Fin m

/-- Global nodal degree-of-freedom index `(e, i, j, c)` over `nE` elements. -/
abbrev GlobalDof (nE N m : ℕ) : Type := Fin nE × ElemDof N m

/-- Extract the `m`-component state vector at element `e` and Gauss–Legendre node `(i, j)`. -/
def nodeState {nE N m : ℕ} (w : GlobalDof nE N m → ℝ) (e : Fin nE)
    (i j : Fin (N + 1)) : Fin m → ℝ :=
  fun c ↦ w (e, i, j, c)

@[simp]
lemma nodeState_apply {nE N m : ℕ} (w : GlobalDof nE N m → ℝ) (e : Fin nE)
    (i j : Fin (N + 1)) (c : Fin m) :
    nodeState w e i j c = w (e, i, j, c) := rfl

/-- Continuous linear map extracting `nodeState v e i j`. -/
noncomputable def nodeStateCLM {nE N m : ℕ} (e : Fin nE) (i j : Fin (N + 1)) :
    (GlobalDof nE N m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v ↦ nodeState v e i j
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : (GlobalDof nE N m → ℝ) →ₗ[ℝ] (Fin m → ℝ))

lemma nodeStateCLM_apply {nE N m : ℕ} (e : Fin nE) (i j : Fin (N + 1))
    (w : GlobalDof nE N m → ℝ) :
    nodeStateCLM e i j w = nodeState w e i j := rfl

lemma hasFDerivAt_nodeState {nE N m : ℕ} (w : GlobalDof nE N m → ℝ) (e : Fin nE)
    (i j : Fin (N + 1)) :
    HasFDerivAt (fun u : GlobalDof nE N m → ℝ ↦ nodeState u e i j)
      (nodeStateCLM e i j) w :=
  (nodeStateCLM e i j).hasFDerivAt

/-- A conforming 2D quadrilateral DGSEM mesh with `nE` elements of polynomial degree `N`,
carrying the nodal Jacobian determinants `jGeo`, contravariant metric terms `metric`,
face surface elements `surfElem`, outward face normals `normal`, and periodic/interior
face-partner indices `(partnerElem, partnerNode)`. Faces are indexed by `(dir, isPos)` where
`dir = 0` (`-ξ₁ / +ξ₁`) and `dir = 1` (`-ξ₂ / +ξ₂`), and `isPos = true` corresponds to `+1`. -/
structure CurvilinearQuadMesh2D (nE N : ℕ) where
  /-- Nodal Jacobian determinant `J_geo` at `(e, i, j)`. -/
  jGeo : Fin nE → Fin (N + 1) → Fin (N + 1) → ℝ
  /-- Strict positivity of `J_geo`. -/
  jGeo_pos : ∀ e i j, 0 < jGeo e i j
  /-- Contravariant metric entries `J a^dir_d` at `(e, dir, i, j, d)`. -/
  metric : Fin nE → Fin 2 → Fin (N + 1) → Fin (N + 1) → Fin 2 → ℝ
  /-- Boundary face surface Jacobian `ŝ` on face `(e, dir, isPos, q)`. -/
  surfElem : Fin nE → Fin 2 → Bool → Fin (N + 1) → ℝ
  /-- Outward physical unit normal vector `n` on face `(e, dir, isPos, q)`. -/
  normal : Fin nE → Fin 2 → Bool → Fin (N + 1) → Fin 2 → ℝ
  /-- Conforming neighbor face `(e', dir', isPos', q')` across face `(e, dir, isPos, q)`. -/
  partner : Fin nE → Fin 2 → Bool → Fin (N + 1) → Fin nE × Fin 2 × Bool × Fin (N + 1)
  /-- Involution property of face pairing. -/
  partner_involutive : ∀ e dir isPos q,
    let p := partner e dir isPos q
    partner p.1 p.2.1 p.2.2.1 p.2.2.2 = (e, dir, isPos, q)
  /-- Matching surface element across shared faces. -/
  surfElem_partner : ∀ e dir isPos q,
    let p := partner e dir isPos q
    surfElem p.1 p.2.1 p.2.2.1 p.2.2.2 = surfElem e dir isPos q
  /-- Opposite outward normals across shared faces. -/
  normal_partner : ∀ e dir isPos q,
    let p := partner e dir isPos q
    normal p.1 p.2.1 p.2.2.1 p.2.2.2 = -normal e dir isPos q

private lemma wrapStep_involutive {n idx : ℕ} (hn : 0 < n) (hidx : idx < n) (isPos : Bool) :
    (if !isPos then ((if isPos then (idx + 1) % n else (idx + n - 1) % n) + 1) % n
      else ((if isPos then (idx + 1) % n else (idx + n - 1) % n) + n - 1) % n) = idx := by
  cases isPos
  · simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show idx + n - 1 + 1 = idx + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hidx]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
    have hrew : (idx + 1) % n + n - 1 = (idx + 1) % n + (n - 1) := by omega
    rw [hrew, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show idx + 1 + (n - 1) = idx + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hidx]

private lemma mul_add_div_of_lt {a b ny : ℕ} (hb : b < ny) : (a * ny + b) / ny = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, add_zero]

private lemma mul_add_mod_of_lt {a b ny : ℕ} (hb : b < ny) : (a * ny + b) % ny = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- Concrete periodic uniform Cartesian rectangular mesh with `nx * ny` elements of width `hx, hy`
(`0 < hx`, `0 < hy`), directly instantiating `CurvilinearQuadMesh2D`. -/
noncomputable def cartesianQuadMesh2D (nx ny N : ℕ) [NeZero nx] [NeZero ny]
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) :
    CurvilinearQuadMesh2D (nx * ny) N where
  jGeo := fun _ _ _ ↦ (hx / 2) * (hy / 2)
  jGeo_pos := fun _ _ _ ↦ mul_pos (half_pos hhx) (half_pos hhy)
  metric := fun _ dir _ _ d ↦
    if dir = 0 then (if d = 0 then hy / 2 else 0) else (if d = 1 then hx / 2 else 0)
  surfElem := fun _ dir _ _ ↦ if dir = 0 then hy / 2 else hx / 2
  normal := fun _ dir isPos _ ↦
    let s : ℝ := if isPos then 1 else -1
    if dir = 0 then ![s, 0] else ![0, s]
  partner := fun e dir isPos q ↦
    let ix := e.val / ny
    let iy := e.val % ny
    have hny : 0 < ny := NeZero.pos ny
    have hnx : 0 < nx := NeZero.pos nx
    let ix' := if dir = 0 then (if isPos then (ix + 1) % nx else (ix + nx - 1) % nx) else ix
    let iy' := if dir = 0 then iy else (if isPos then (iy + 1) % ny else (iy + ny - 1) % ny)
    have hix' : ix' < nx := by
      dsimp only [ix']
      split_ifs
      · exact Nat.mod_lt _ hnx
      · exact Nat.mod_lt _ hnx
      · exact Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, e.isLt])
    have hiy' : iy' < ny := by
      dsimp only [iy']
      split_ifs
      · exact Nat.mod_lt _ hny
      · exact Nat.mod_lt _ hny
      · exact Nat.mod_lt _ hny
    have he' : ix' * ny + iy' < nx * ny := by
      calc ix' * ny + iy' < ix' * ny + ny := Nat.add_lt_add_left hiy' _
        _ = (ix' + 1) * ny := by ring
        _ ≤ nx * ny := Nat.mul_le_mul_right ny hix'
    (⟨ix' * ny + iy', he'⟩, dir, !isPos, q)
  partner_involutive := by
    intro e dir isPos q
    have hnx : 0 < nx := NeZero.pos nx
    have hny : 0 < ny := NeZero.pos ny
    have hix : e.val / ny < nx := Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, e.isLt])
    have hiy : e.val % ny < ny := Nat.mod_lt _ hny
    fin_cases dir <;> cases isPos
    · ext
      · have hstep := wrapStep_involutive hnx hix false
        simp only [Fin.zero_eta, ↓reduceIte, Bool.not_false, Bool.false_eq_true] at hstep ⊢
        rw [mul_add_div_of_lt hiy, mul_add_mod_of_lt hiy, hstep, Nat.mul_comm, Nat.div_add_mod]
      · rfl
      · rfl
      · rfl
    · ext
      · have hstep := wrapStep_involutive hnx hix true
        simp only [Fin.zero_eta, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hstep ⊢
        rw [mul_add_div_of_lt hiy, mul_add_mod_of_lt hiy, hstep, Nat.mul_comm, Nat.div_add_mod]
      · rfl
      · rfl
      · rfl
    · ext
      · have hwlt : (e.val % ny + ny - 1) % ny < ny := Nat.mod_lt _ hny
        have hstep := wrapStep_involutive hny hiy false
        simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Bool.not_false,
          Bool.false_eq_true] at hstep ⊢
        rw [mul_add_div_of_lt hwlt, mul_add_mod_of_lt hwlt, hstep, Nat.mul_comm, Nat.div_add_mod]
      · rfl
      · rfl
      · rfl
    · ext
      · have hwlt : (e.val % ny + 1) % ny < ny := Nat.mod_lt _ hny
        have hstep := wrapStep_involutive hny hiy true
        simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Bool.not_true,
          Bool.false_eq_true] at hstep ⊢
        rw [mul_add_div_of_lt hwlt, mul_add_mod_of_lt hwlt, hstep, Nat.mul_comm, Nat.div_add_mod]
      · rfl
      · rfl
      · rfl
  surfElem_partner := fun _ dir _ _ ↦ by fin_cases dir <;> rfl
  normal_partner := fun _ dir isPos _ ↦ by
    fin_cases dir <;> cases isPos <;> ext d <;> fin_cases d <;> simp

@[simp]
lemma cartesianQuadMesh2D_jGeo {nx ny N : ℕ} [NeZero nx] [NeZero ny] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (e : Fin (nx * ny)) (i j : Fin (N + 1)) :
    (cartesianQuadMesh2D nx ny N hhx hhy).jGeo e i j = (hx / 2) * (hy / 2) := rfl

@[simp]
lemma cartesianQuadMesh2D_metric {nx ny N : ℕ} [NeZero nx] [NeZero ny] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (e : Fin (nx * ny)) (dir : Fin 2)
    (i j : Fin (N + 1)) (d : Fin 2) :
    (cartesianQuadMesh2D nx ny N hhx hhy).metric e dir i j d =
      if dir = 0 then (if d = 0 then hy / 2 else 0) else (if d = 1 then hx / 2 else 0) := rfl

@[simp]
lemma cartesianQuadMesh2D_surfElem {nx ny N : ℕ} [NeZero nx] [NeZero ny] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (e : Fin (nx * ny)) (dir : Fin 2) (isPos : Bool)
    (q : Fin (N + 1)) :
    (cartesianQuadMesh2D nx ny N hhx hhy).surfElem e dir isPos q =
      if dir = 0 then hy / 2 else hx / 2 := rfl

@[simp]
lemma cartesianQuadMesh2D_normal {nx ny N : ℕ} [NeZero nx] [NeZero ny] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (e : Fin (nx * ny)) (dir : Fin 2) (isPos : Bool)
    (q : Fin (N + 1)) :
    (cartesianQuadMesh2D nx ny N hhx hhy).normal e dir isPos q =
      let s : ℝ := if isPos then 1 else -1
      if dir = 0 then ![s, 0] else ![0, s] := rfl

/-! ### Polynomial edge traces and Lax–Friedrichs numerical fluxes -/

/-- Reference endpoint coordinate `±1` for `isPos : Bool`. -/
def faceCoord (isPos : Bool) : ℝ := if isPos then 1 else -1

/-- Interior boundary state `w^L` evaluated at Gauss–Legendre face node `q` on `(e, dir, isPos)`
via `Lagrange.nodalReconstruct` on `glRefNodes N` (`MD-DGSEM.tex:53`). -/
noncomputable def faceLeftState {nE N m : ℕ} (w : GlobalDof nE N m → ℝ)
    (e : Fin nE) (dir : Fin 2) (isPos : Bool) (q : Fin (N + 1)) : Fin m → ℝ :=
  fun c ↦
    if dir = 0 then
      Lagrange.nodalReconstruct (glRefNodes N) (fun i ↦ w (e, i, q, c)) (faceCoord isPos)
    else
      Lagrange.nodalReconstruct (glRefNodes N) (fun j ↦ w (e, q, j, c)) (faceCoord isPos)

/-- `faceLeftState` is a continuous linear map in the global DOF vector `w`. -/
noncomputable def faceLeftStateCLM {nE N m : ℕ} (e : Fin nE) (dir : Fin 2) (isPos : Bool)
    (q : Fin (N + 1)) : (GlobalDof nE N m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ faceLeftState w e dir isPos q
      map_add' := fun u v ↦ by
        ext c
        simp only [faceLeftState, Pi.add_apply, Lagrange.nodalReconstruct_apply]
        split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by
        ext c
        simp only [faceLeftState, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Lagrange.nodalReconstruct_apply]
        split_ifs <;> simp [Finset.mul_sum, mul_left_comm] }

lemma faceLeftStateCLM_apply {nE N m : ℕ} (e : Fin nE) (dir : Fin 2) (isPos : Bool)
    (q : Fin (N + 1)) (w : GlobalDof nE N m → ℝ) :
    faceLeftStateCLM e dir isPos q w = faceLeftState w e dir isPos q := rfl

lemma hasFDerivAt_faceLeftState {nE N m : ℕ} (e : Fin nE) (dir : Fin 2) (isPos : Bool)
    (q : Fin (N + 1)) (w : GlobalDof nE N m → ℝ) :
    HasFDerivAt (fun u : GlobalDof nE N m → ℝ ↦ faceLeftState u e dir isPos q)
      (faceLeftStateCLM e dir isPos q) w :=
  (faceLeftStateCLM e dir isPos q).hasFDerivAt

/-- Exterior neighbor boundary state `w^R` across face `(e, dir, isPos, q)`. -/
noncomputable def faceRightState {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (w : GlobalDof nE N m → ℝ) (e : Fin nE) (dir : Fin 2) (isPos : Bool)
    (q : Fin (N + 1)) : Fin m → ℝ :=
  let p := mesh.partner e dir isPos q
  faceLeftState w p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Continuous linear map for `faceRightState`. -/
noncomputable def faceRightStateCLM {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (e : Fin nE) (dir : Fin 2) (isPos : Bool) (q : Fin (N + 1)) :
    (GlobalDof nE N m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  let p := mesh.partner e dir isPos q
  faceLeftStateCLM p.1 p.2.1 p.2.2.1 p.2.2.2

@[simp]
lemma faceRightStateCLM_apply {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (e : Fin nE) (dir : Fin 2) (isPos : Bool) (q : Fin (N + 1)) (w : GlobalDof nE N m → ℝ) :
    faceRightStateCLM mesh e dir isPos q w = faceRightState mesh w e dir isPos q := rfl

lemma hasFDerivAt_faceRightState {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (e : Fin nE) (dir : Fin 2) (isPos : Bool) (q : Fin (N + 1)) (w : GlobalDof nE N m → ℝ) :
    HasFDerivAt (fun u : GlobalDof nE N m → ℝ ↦ faceRightState mesh u e dir isPos q)
      (faceRightStateCLM mesh e dir isPos q) w :=
  (faceRightStateCLM mesh e dir isPos q).hasFDerivAt

/-- Constant-state property of `faceLeftState`: a state constant across element `e` evaluates to
that constant on every face (`Lagrange.sum_basis`). -/
theorem faceLeftState_const {nE N m : ℕ} (w₀ : Fin m → ℝ) (e : Fin nE) (dir : Fin 2)
    (isPos : Bool) (q : Fin (N + 1)) :
    faceLeftState (fun _ : GlobalDof nE N m ↦ 0) e dir isPos q = 0 ∧
      faceLeftState (fun dof : GlobalDof nE N m ↦ w₀ dof.2.2.2) e dir isPos q = w₀ := by
  refine ⟨by ext c; simp [faceLeftState, Lagrange.nodalReconstruct_apply], funext fun c ↦ ?_⟩
  have hsum := Lagrange.nodalReconstruct_const (injective_glRefNodes N) (w₀ c) (faceCoord isPos)
  simp only [faceLeftState]
  split_ifs <;> exact hsum

/-- Global Lax–Friedrichs numerical flux (`eq:Riemann`, `MD-DGSEM.tex:51` repaired):
`f*(wL, wR, n) = (1/2) (F(wL) + F(wR)) · n + lam(n) (wL - wR)`. -/
noncomputable def dgsemLaxFriedrichs {m : ℕ} (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (wL wR : Fin m → ℝ) (n : Fin 2 → ℝ) : Fin m → ℝ :=
  fun c ↦
    (1 / 2 : ℝ) * ∑ d : Fin 2, (F wL d c + F wR d c) * n d + Matrix.mulVec (lam n) (wL - wR) c

/-- Linearized global Lax–Friedrichs numerical flux (`MD-DGSEM.tex:87` repaired):
`f̃*(wL, wR, σL, σR, n) = (1/2) (DF(wL) σL + DF(wR) σR) · n + lam(n) (σL - σR)`. -/
noncomputable def dgsemLinearizedFlux {m : ℕ}
    (DF : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin 2 → Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (wL wR σL σR : Fin m → ℝ) (n : Fin 2 → ℝ) : Fin m → ℝ :=
  fun c ↦
    (1 / 2 : ℝ) * ∑ d : Fin 2, (DF wL σL d c + DF wR σR d c) * n d +
      Matrix.mulVec (lam n) (σL - σR) c

/-- Conservation across opposing faces: whenever `lam (-n) = lam n`, the Lax–Friedrichs fluxes
on opposite sides of an interface sum identically to zero. -/
theorem dgsemLaxFriedrichs_conservative {m : ℕ}
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hlam : ∀ n, lam (-n) = lam n)
    (wL wR : Fin m → ℝ) (n : Fin 2 → ℝ) :
    dgsemLaxFriedrichs F lam wL wR n + dgsemLaxFriedrichs F lam wR wL (-n) = 0 := by
  ext c
  simp only [dgsemLaxFriedrichs, Pi.add_apply, Pi.zero_apply, Pi.neg_apply, hlam n]
  have hmv : Matrix.mulVec (lam n) (wR - wL) c = -Matrix.mulVec (lam n) (wL - wR) c := by
    have hsub : wR - wL = -(wL - wR) := by abel
    rw [hsub, Matrix.mulVec_neg, Pi.neg_apply]
  rw [hmv, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- Consistency of `dgsemLaxFriedrichs`: when `wL = wR = w`, it reduces to `F(w) · n`. -/
theorem dgsemLaxFriedrichs_consistent {m : ℕ}
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) (n : Fin 2 → ℝ) :
    dgsemLaxFriedrichs F lam w w n = fun c ↦ ∑ d : Fin 2, F w d c * n d := by
  ext c
  simp only [dgsemLaxFriedrichs, sub_self, Matrix.mulVec_zero, Pi.zero_apply, add_zero,
    Fin.sum_univ_two]
  ring

/-! ### Discrete DGSEM operators `R^(1)_h` (`eq:DGSEM_wt`) and `R^(2)_h` (`eq:DGSEM_wtt`) -/

/-- Transformed contravariant reference flux `ℱ̂^dir_{e,i,j} = ∑ d, J a^dir_d F^d(w_{e,i,j})`. -/
def contraFlux {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ)) (w : GlobalDof nE N m → ℝ)
    (e : Fin nE) (dir : Fin 2) (i j : Fin (N + 1)) (c : Fin m) : ℝ :=
  ∑ d : Fin 2, mesh.metric e dir i j d * F (nodeState w e i j) d c

@[simp]
lemma contraFlux_apply {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ)) (w : GlobalDof nE N m → ℝ)
    (e : Fin nE) (dir : Fin 2) (i j : Fin (N + 1)) (c : Fin m) :
    contraFlux mesh F w e dir i j c =
      ∑ d : Fin 2, mesh.metric e dir i j d * F (nodeState w e i j) d c := rfl

/-- Directional linearized contravariant reference flux `∑ d, J a^dir_d (DF(w) σ)^d`. -/
def contraLinearizedFlux {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (DF : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin 2 → Fin m → ℝ))
    (w σ : GlobalDof nE N m → ℝ) (e : Fin nE) (dir : Fin 2)
    (i j : Fin (N + 1)) (c : Fin m) : ℝ :=
  ∑ d : Fin 2, mesh.metric e dir i j d * DF (nodeState w e i j) (nodeState σ e i j) d c

/-- Generalized directional DGSEM operator parameterized by an arbitrary state-dependent linear
flux derivative `DF : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin 2 → Fin m → ℝ)`.
Evaluated at `DF = fderiv ℝ F`, this equals `dgsemR2`; evaluated at linear `F`, this matches
`dgsemR1`.
-/
noncomputable def dgsemLinearizedOp {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (DF : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin 2 → Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ : GlobalDof nE N m → ℝ) (dof : GlobalDof nE N m) : ℝ :=
  let e := dof.1
  let i := dof.2.1
  let j := dof.2.2.1
  let c := dof.2.2.2
  let ξ := glRefNodes N
  let ω := glRefWeights N
  let Dhat := collocDiffMatrix ξ ω
  let vol1 := ∑ l : Fin (N + 1), Dhat i l * contraLinearizedFlux mesh DF w σ e 0 l j c
  let surfPos1 := dgsemLinearizedFlux DF lam
    (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
    (faceLeftState σ e 0 true j) (faceRightState mesh σ e 0 true j)
    (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j * scaledLagrange ξ ω i 1
  let surfNeg1 := dgsemLinearizedFlux DF lam
    (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
    (faceLeftState σ e 0 false j) (faceRightState mesh σ e 0 false j)
    (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j * scaledLagrange ξ ω i (-1)
  let vol2 := ∑ μ : Fin (N + 1), Dhat j μ * contraLinearizedFlux mesh DF w σ e 1 i μ c
  let surfPos2 := dgsemLinearizedFlux DF lam
    (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
    (faceLeftState σ e 1 true i) (faceRightState mesh σ e 1 true i)
    (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i * scaledLagrange ξ ω j 1
  let surfNeg2 := dgsemLinearizedFlux DF lam
    (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
    (faceLeftState σ e 1 false i) (faceRightState mesh σ e 1 false i)
    (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i * scaledLagrange ξ ω j (-1)
  (-(mesh.jGeo e i j)⁻¹) * (vol1 + (surfPos1 + surfNeg1) + vol2 + (surfPos2 + surfNeg2))

/-- First-derivative 2D DGSEM operator `R^(1)_h(w)` (`MD-DGSEM.tex`, `eq:DGSEM_wt`). -/
noncomputable def dgsemR1 {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) (dof : GlobalDof nE N m) : ℝ :=
  let e := dof.1
  let i := dof.2.1
  let j := dof.2.2.1
  let c := dof.2.2.2
  let ξ := glRefNodes N
  let ω := glRefWeights N
  let Dhat := collocDiffMatrix ξ ω
  let vol1 := ∑ l : Fin (N + 1), Dhat i l * contraFlux mesh F w e 0 l j c
  let surfPos1 := dgsemLaxFriedrichs F lam
    (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
    (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j * scaledLagrange ξ ω i 1
  let surfNeg1 := dgsemLaxFriedrichs F lam
    (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
    (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j * scaledLagrange ξ ω i (-1)
  let vol2 := ∑ μ : Fin (N + 1), Dhat j μ * contraFlux mesh F w e 1 i μ c
  let surfPos2 := dgsemLaxFriedrichs F lam
    (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
    (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i * scaledLagrange ξ ω j 1
  let surfNeg2 := dgsemLaxFriedrichs F lam
    (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
    (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i * scaledLagrange ξ ω j (-1)
  (-(mesh.jGeo e i j)⁻¹) * (vol1 + (surfPos1 + surfNeg1) + vol2 + (surfPos2 + surfNeg2))

/-- Second-derivative 2D DGSEM operator `R^(2)_h(w, σ)` (`MD-DGSEM.tex`, `eq:DGSEM_wtt`). -/
noncomputable def dgsemR2 {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ : GlobalDof nE N m → ℝ) (dof : GlobalDof nE N m) : ℝ :=
  dgsemLinearizedOp mesh (fderiv ℝ F) lam w σ dof

/-! ### Collocated Weak Form, Weak-to-Strong Equivalence, and Free-Stream Preservation -/

/-- Collocated Gauss–Legendre 2D DGSEM weak form residual (`MD-DGSEM.tex`, `eq:weakform`
transformed to reference space `[-1, 1]^2`) tested against discrete nodal test function `φ`. -/
noncomputable def dgsemWeakResidual {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w wt φ : GlobalDof nE N m → ℝ) : ℝ :=
  let ξ := glRefNodes N
  let ω := glRefWeights N
  let ℓ := fun i t ↦ (Lagrange.basis Finset.univ ξ i).eval t
  let ℓ' := fun i t ↦ (Lagrange.basis Finset.univ ξ i).derivative.eval t
  ∑ e : Fin nE, ∑ c : Fin m,
    ((∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        ω i * ω j * mesh.jGeo e i j * wt (e, i, j, c) * φ (e, i, j, c)) -
     (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (∑ l : Fin (N + 1), ω l * ω j * contraFlux mesh F w e 0 l j c * ℓ' i (ξ l) +
         ∑ μ : Fin (N + 1), ω i * ω μ * contraFlux mesh F w e 1 i μ c * ℓ' j (ξ μ)) *
          φ (e, i, j, c)) +
     (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (dgsemLaxFriedrichs F lam (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
            (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j * ω j * ℓ i 1 +
         dgsemLaxFriedrichs F lam (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
            (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j * ω j * ℓ i (-1) +
         dgsemLaxFriedrichs F lam (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
            (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i * ω i * ℓ j 1 +
         dgsemLaxFriedrichs F lam (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
            (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i * ω i * ℓ j (-1)) *
          φ (e, i, j, c)))

/-- **Weak-to-strong collocated equivalence**: `wt = dgsemR1 mesh F lam w` solves
`dgsemWeakResidual mesh F lam w wt φ = 0` for every nodal test function `φ`, matching `eq:weakform`
to `eq:DGSEM_wt`. -/
theorem dgsemWeakResidual_dgsemR1_eq_zero {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w φ : GlobalDof nE N m → ℝ) :
    dgsemWeakResidual mesh F lam w (dgsemR1 mesh F lam w) φ = 0 := by
  classical
  simp only [dgsemWeakResidual, dgsemR1]
  refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  have hmass : ∀ i j : Fin (N + 1),
      glRefWeights N i * glRefWeights N j * mesh.jGeo e i j *
        ((-(mesh.jGeo e i j)⁻¹) *
          ((∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
              contraFlux mesh F w e 0 l j c) +
           (dgsemLaxFriedrichs F lam (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
              (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j *
              scaledLagrange (glRefNodes N) (glRefWeights N) i 1 +
            dgsemLaxFriedrichs F lam (faceLeftState w e 0 false j)
              (faceRightState mesh w e 0 false j)
              (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j *
              scaledLagrange (glRefNodes N) (glRefWeights N) i (-1)) +
           (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
              contraFlux mesh F w e 1 i μ c) +
           (dgsemLaxFriedrichs F lam (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
              (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i *
              scaledLagrange (glRefNodes N) (glRefWeights N) j 1 +
            dgsemLaxFriedrichs F lam (faceLeftState w e 1 false i)
              (faceRightState mesh w e 1 false i)
              (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i *
              scaledLagrange (glRefNodes N) (glRefWeights N) j (-1)))) =
      (∑ l : Fin (N + 1), glRefWeights N l * glRefWeights N j *
          contraFlux mesh F w e 0 l j c *
          (Lagrange.basis Finset.univ (glRefNodes N) i).derivative.eval (glRefNodes N l) +
       ∑ μ : Fin (N + 1), glRefWeights N i * glRefWeights N μ *
          contraFlux mesh F w e 1 i μ c *
          (Lagrange.basis Finset.univ (glRefNodes N) j).derivative.eval (glRefNodes N μ)) -
      (dgsemLaxFriedrichs F lam (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
          (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j * glRefWeights N j *
          (Lagrange.basis Finset.univ (glRefNodes N) i).eval 1 +
       dgsemLaxFriedrichs F lam (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
          (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j * glRefWeights N j *
          (Lagrange.basis Finset.univ (glRefNodes N) i).eval (-1) +
       dgsemLaxFriedrichs F lam (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
          (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i * glRefWeights N i *
          (Lagrange.basis Finset.univ (glRefNodes N) j).eval 1 +
       dgsemLaxFriedrichs F lam (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
          (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i * glRefWeights N i *
          (Lagrange.basis Finset.univ (glRefNodes N) j).eval (-1)) := by
    intro i j
    have hj : mesh.jGeo e i j ≠ 0 := (mesh.jGeo_pos e i j).ne'
    have hwi : glRefWeights N i ≠ 0 := (glRefWeights_pos N i).ne'
    have hwj : glRefWeights N j ≠ 0 := (glRefWeights_pos N j).ne'
    simp only [collocDiffMatrix_apply, scaledLagrange_apply]
    have hcancel : ∀ a b : ℝ, a ≠ 0 →
        glRefWeights N i * glRefWeights N j * a * ((-a⁻¹) * b) =
          -(glRefWeights N i * glRefWeights N j * b) := fun a b ha ↦ by
      rw [show glRefWeights N i * glRefWeights N j * a * ((-a⁻¹) * b) =
        -(a * a⁻¹) * (glRefWeights N i * glRefWeights N j * b) by ring,
        mul_inv_cancel₀ ha, neg_one_mul]
    rw [hcancel _ _ hj]
    have hs1 : glRefWeights N i * glRefWeights N j *
        (∑ l : Fin (N + 1), -(glRefWeights N l / glRefWeights N i) *
          (Lagrange.basis Finset.univ (glRefNodes N) i).derivative.eval (glRefNodes N l) *
          contraFlux mesh F w e 0 l j c) =
        -(∑ l : Fin (N + 1), glRefWeights N l * glRefWeights N j *
          contraFlux mesh F w e 0 l j c *
          (Lagrange.basis Finset.univ (glRefNodes N) i).derivative.eval (glRefNodes N l)) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      field_simp [hwi]
    have hs2 : glRefWeights N i * glRefWeights N j *
        (∑ μ : Fin (N + 1), -(glRefWeights N μ / glRefWeights N j) *
          (Lagrange.basis Finset.univ (glRefNodes N) j).derivative.eval (glRefNodes N μ) *
          contraFlux mesh F w e 1 i μ c) =
        -(∑ μ : Fin (N + 1), glRefWeights N i * glRefWeights N μ *
          contraFlux mesh F w e 1 i μ c *
          (Lagrange.basis Finset.univ (glRefNodes N) j).derivative.eval (glRefNodes N μ)) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      field_simp [hwj]
    have hb1 : ∀ t f : ℝ, glRefWeights N i * glRefWeights N j *
        (f * ((Lagrange.basis Finset.univ (glRefNodes N) i).eval t / glRefWeights N i)) =
        f * glRefWeights N j * (Lagrange.basis Finset.univ (glRefNodes N) i).eval t := fun t f ↦ by
      field_simp [hwi]
    have hb2 : ∀ t f : ℝ, glRefWeights N i * glRefWeights N j *
        (f * ((Lagrange.basis Finset.univ (glRefNodes N) j).eval t / glRefWeights N j)) =
        f * glRefWeights N i * (Lagrange.basis Finset.univ (glRefNodes N) j).eval t := fun t f ↦ by
      field_simp [hwj]
    simp only [mul_add]
    rw [hs1, hs2, hb1 1, hb1 (-1), hb2 1, hb2 (-1)]
    ring
  have hsum : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      glRefWeights N i * glRefWeights N j * mesh.jGeo e i j *
        ((-(mesh.jGeo e i j)⁻¹) *
          ((∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
              contraFlux mesh F w e 0 l j c) +
           (dgsemLaxFriedrichs F lam (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
              (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j *
              scaledLagrange (glRefNodes N) (glRefWeights N) i 1 +
            dgsemLaxFriedrichs F lam (faceLeftState w e 0 false j)
              (faceRightState mesh w e 0 false j)
              (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j *
              scaledLagrange (glRefNodes N) (glRefWeights N) i (-1)) +
           (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
              contraFlux mesh F w e 1 i μ c) +
           (dgsemLaxFriedrichs F lam (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
              (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i *
              scaledLagrange (glRefNodes N) (glRefWeights N) j 1 +
            dgsemLaxFriedrichs F lam (faceLeftState w e 1 false i)
              (faceRightState mesh w e 1 false i)
              (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i *
              scaledLagrange (glRefNodes N) (glRefWeights N) j (-1)))) *
        φ (e, i, j, c) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (((∑ l : Fin (N + 1), glRefWeights N l * glRefWeights N j *
            contraFlux mesh F w e 0 l j c *
            (Lagrange.basis Finset.univ (glRefNodes N) i).derivative.eval (glRefNodes N l) +
          ∑ μ : Fin (N + 1), glRefWeights N i * glRefWeights N μ *
            contraFlux mesh F w e 1 i μ c *
            (Lagrange.basis Finset.univ (glRefNodes N) j).derivative.eval (glRefNodes N μ)) *
            φ (e, i, j, c)) -
         ((dgsemLaxFriedrichs F lam (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
            (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j * glRefWeights N j *
            (Lagrange.basis Finset.univ (glRefNodes N) i).eval 1 +
          dgsemLaxFriedrichs F lam (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
            (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j * glRefWeights N j *
            (Lagrange.basis Finset.univ (glRefNodes N) i).eval (-1) +
          dgsemLaxFriedrichs F lam (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
            (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i * glRefWeights N i *
            (Lagrange.basis Finset.univ (glRefNodes N) j).eval 1 +
          dgsemLaxFriedrichs F lam (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
            (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i * glRefWeights N i *
            (Lagrange.basis Finset.univ (glRefNodes N) j).eval (-1)) * φ (e, i, j, c))) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (congrArg (· * φ (e, i, j, c)) (hmass i j)).trans (sub_mul _ _ _)
  rw [hsum]
  simp_rw [Finset.sum_sub_distrib]
  ring

/-- **Exact weak-to-strong collocated characterization (`eq:weakform` ↔ `eq:DGSEM_wt`)**:
a nodal time-derivative array `wt` satisfies `dgsemWeakResidual mesh F lam w wt φ = 0` for all
test functions `φ` if and only if `wt = dgsemR1 mesh F lam w`. -/
theorem eq_dgsemR1_iff_forall_dgsemWeakResidual_eq_zero {nE N m : ℕ}
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w wt : GlobalDof nE N m → ℝ) :
    wt = dgsemR1 mesh F lam w ↔ ∀ φ, dgsemWeakResidual mesh F lam w wt φ = 0 := by
  classical
  refine ⟨fun h φ ↦ h ▸ dgsemWeakResidual_dgsemR1_eq_zero mesh F lam w φ, fun h ↦ ?_⟩
  ext ⟨e₀, i₀, j₀, c₀⟩
  let φ₀ : GlobalDof nE N m → ℝ := Pi.single (e₀, i₀, j₀, c₀) 1
  have hdiff : dgsemWeakResidual mesh F lam w wt φ₀ -
      dgsemWeakResidual mesh F lam w (dgsemR1 mesh F lam w) φ₀ = 0 := by
    rw [h φ₀, dgsemWeakResidual_dgsemR1_eq_zero, sub_self]
  have hexpand : dgsemWeakResidual mesh F lam w wt φ₀ -
      dgsemWeakResidual mesh F lam w (dgsemR1 mesh F lam w) φ₀ =
      ∑ e : Fin nE, ∑ c : Fin m, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        glRefWeights N i * glRefWeights N j * mesh.jGeo e i j *
          (wt (e, i, j, c) - dgsemR1 mesh F lam w (e, i, j, c)) * φ₀ (e, i, j, c) := by
    dsimp only [dgsemWeakResidual]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show ∀ a b s d : ℝ, a - b + s - (d - b + s) = a - d from fun _ _ _ _ ↦ by ring,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand] at hdiff
  have hsingle : (∑ e : Fin nE, ∑ c : Fin m, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        glRefWeights N i * glRefWeights N j * mesh.jGeo e i j *
          (wt (e, i, j, c) - dgsemR1 mesh F lam w (e, i, j, c)) * φ₀ (e, i, j, c)) =
      glRefWeights N i₀ * glRefWeights N j₀ * mesh.jGeo e₀ i₀ j₀ *
        (wt (e₀, i₀, j₀, c₀) - dgsemR1 mesh F lam w (e₀, i₀, j₀, c₀)) := by
    rw [Finset.sum_eq_single e₀]
    · rw [Finset.sum_eq_single c₀]
      · rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp [φ₀]
          · intro j _ hj; simp [φ₀, hj]
          · simp
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [φ₀, hi]
        · simp
      · intro c _ hc
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [φ₀, hc]
      · simp
    · intro e _ he
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun j _ ↦ ?_
      simp [φ₀, he]
    · simp
  rw [hsingle] at hdiff
  have hpos : 0 < glRefWeights N i₀ * glRefWeights N j₀ * mesh.jGeo e₀ i₀ j₀ :=
    mul_pos (mul_pos (glRefWeights_pos N i₀) (glRefWeights_pos N j₀)) (mesh.jGeo_pos e₀ i₀ j₀)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hpos.ne')

/-- Collocated Gauss–Legendre 2D DGSEM weak-form residual for the second temporal derivative
`w_{tt}` with auxiliary variable `σ = R^(1)_h(w)`. -/
noncomputable def dgsemWeakResidual2 {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ wtt φ : GlobalDof nE N m → ℝ) : ℝ :=
  let ξ := glRefNodes N
  let ω := glRefWeights N
  let ℓ := fun i t ↦ (Lagrange.basis Finset.univ ξ i).eval t
  let ℓ' := fun i t ↦ (Lagrange.basis Finset.univ ξ i).derivative.eval t
  let DF := fderiv ℝ F
  ∑ e : Fin nE, ∑ c : Fin m,
    ((∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        ω i * ω j * mesh.jGeo e i j * wtt (e, i, j, c) * φ (e, i, j, c)) -
     (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (∑ l : Fin (N + 1), ω l * ω j * contraLinearizedFlux mesh DF w σ e 0 l j c * ℓ' i (ξ l) +
         ∑ μ : Fin (N + 1), ω i * ω μ * contraLinearizedFlux mesh DF w σ e 1 i μ c * ℓ' j (ξ μ)) *
          φ (e, i, j, c)) +
     (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (dgsemLinearizedFlux DF lam
            (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
            (faceLeftState σ e 0 true j) (faceRightState mesh σ e 0 true j)
            (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j * ω j * ℓ i 1 +
         dgsemLinearizedFlux DF lam
            (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
            (faceLeftState σ e 0 false j) (faceRightState mesh σ e 0 false j)
            (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j * ω j * ℓ i (-1) +
         dgsemLinearizedFlux DF lam
            (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
            (faceLeftState σ e 1 true i) (faceRightState mesh σ e 1 true i)
            (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i * ω i * ℓ j 1 +
         dgsemLinearizedFlux DF lam
            (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
            (faceLeftState σ e 1 false i) (faceRightState mesh σ e 1 false i)
            (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i * ω i * ℓ j (-1)) *
          φ (e, i, j, c)))

/-- **Exact second-derivative weak-to-strong collocated characterization (`eq:Euler_wtt` ↔
`eq:DGSEM_wtt`)**: a nodal second-derivative array `wtt` satisfies
`dgsemWeakResidual2 mesh F lam w σ wtt φ = 0` for all test functions `φ` if and only if
`wtt = dgsemR2 mesh F lam w σ`. -/
theorem eq_dgsemR2_iff_forall_dgsemWeakResidual2_eq_zero {nE N m : ℕ}
    (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ wtt : GlobalDof nE N m → ℝ) :
    wtt = dgsemR2 mesh F lam w σ ↔ ∀ φ, dgsemWeakResidual2 mesh F lam w σ wtt φ = 0 := by
  classical
  have hzero : ∀ φ, dgsemWeakResidual2 mesh F lam w σ (dgsemR2 mesh F lam w σ) φ = 0 := by
    intro φ
    simp only [dgsemWeakResidual2, dgsemR2, dgsemLinearizedOp]
    refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    have hmass : ∀ i j : Fin (N + 1),
        glRefWeights N i * glRefWeights N j * mesh.jGeo e i j *
          ((-(mesh.jGeo e i j)⁻¹) *
            ((∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
                contraLinearizedFlux mesh (fderiv ℝ F) w σ e 0 l j c) +
             (dgsemLinearizedFlux (fderiv ℝ F) lam
                (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
                (faceLeftState σ e 0 true j) (faceRightState mesh σ e 0 true j)
                (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j *
                scaledLagrange (glRefNodes N) (glRefWeights N) i 1 +
              dgsemLinearizedFlux (fderiv ℝ F) lam
                (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
                (faceLeftState σ e 0 false j) (faceRightState mesh σ e 0 false j)
                (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j *
                scaledLagrange (glRefNodes N) (glRefWeights N) i (-1)) +
             (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
                contraLinearizedFlux mesh (fderiv ℝ F) w σ e 1 i μ c) +
             (dgsemLinearizedFlux (fderiv ℝ F) lam
                (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
                (faceLeftState σ e 1 true i) (faceRightState mesh σ e 1 true i)
                (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i *
                scaledLagrange (glRefNodes N) (glRefWeights N) j 1 +
              dgsemLinearizedFlux (fderiv ℝ F) lam
                (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
                (faceLeftState σ e 1 false i) (faceRightState mesh σ e 1 false i)
                (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i *
                scaledLagrange (glRefNodes N) (glRefWeights N) j (-1)))) =
        (∑ l : Fin (N + 1), glRefWeights N l * glRefWeights N j *
            contraLinearizedFlux mesh (fderiv ℝ F) w σ e 0 l j c *
            (Lagrange.basis Finset.univ (glRefNodes N) i).derivative.eval (glRefNodes N l) +
         ∑ μ : Fin (N + 1), glRefWeights N i * glRefWeights N μ *
            contraLinearizedFlux mesh (fderiv ℝ F) w σ e 1 i μ c *
            (Lagrange.basis Finset.univ (glRefNodes N) j).derivative.eval (glRefNodes N μ)) -
        (dgsemLinearizedFlux (fderiv ℝ F) lam
            (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
            (faceLeftState σ e 0 true j) (faceRightState mesh σ e 0 true j)
            (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j * glRefWeights N j *
            (Lagrange.basis Finset.univ (glRefNodes N) i).eval 1 +
         dgsemLinearizedFlux (fderiv ℝ F) lam
            (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
            (faceLeftState σ e 0 false j) (faceRightState mesh σ e 0 false j)
            (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j * glRefWeights N j *
            (Lagrange.basis Finset.univ (glRefNodes N) i).eval (-1) +
         dgsemLinearizedFlux (fderiv ℝ F) lam
            (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
            (faceLeftState σ e 1 true i) (faceRightState mesh σ e 1 true i)
            (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i * glRefWeights N i *
            (Lagrange.basis Finset.univ (glRefNodes N) j).eval 1 +
         dgsemLinearizedFlux (fderiv ℝ F) lam
            (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
            (faceLeftState σ e 1 false i) (faceRightState mesh σ e 1 false i)
            (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i * glRefWeights N i *
            (Lagrange.basis Finset.univ (glRefNodes N) j).eval (-1)) := by
      intro i j
      have hj : mesh.jGeo e i j ≠ 0 := (mesh.jGeo_pos e i j).ne'
      have hwi : glRefWeights N i ≠ 0 := (glRefWeights_pos N i).ne'
      have hwj : glRefWeights N j ≠ 0 := (glRefWeights_pos N j).ne'
      simp only [collocDiffMatrix_apply, scaledLagrange_apply]
      have hcancel : ∀ a b : ℝ, a ≠ 0 →
          glRefWeights N i * glRefWeights N j * a * ((-a⁻¹) * b) =
            -(glRefWeights N i * glRefWeights N j * b) := fun a b ha ↦ by
        rw [show glRefWeights N i * glRefWeights N j * a * ((-a⁻¹) * b) =
          -(a * a⁻¹) * (glRefWeights N i * glRefWeights N j * b) by ring,
          mul_inv_cancel₀ ha, neg_one_mul]
      rw [hcancel _ _ hj]
      have hs1 : glRefWeights N i * glRefWeights N j *
          (∑ l : Fin (N + 1), -(glRefWeights N l / glRefWeights N i) *
            (Lagrange.basis Finset.univ (glRefNodes N) i).derivative.eval (glRefNodes N l) *
            contraLinearizedFlux mesh (fderiv ℝ F) w σ e 0 l j c) =
          -(∑ l : Fin (N + 1), glRefWeights N l * glRefWeights N j *
            contraLinearizedFlux mesh (fderiv ℝ F) w σ e 0 l j c *
            (Lagrange.basis Finset.univ (glRefNodes N) i).derivative.eval (glRefNodes N l)) := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        field_simp [hwi]
      have hs2 : glRefWeights N i * glRefWeights N j *
          (∑ μ : Fin (N + 1), -(glRefWeights N μ / glRefWeights N j) *
            (Lagrange.basis Finset.univ (glRefNodes N) j).derivative.eval (glRefNodes N μ) *
            contraLinearizedFlux mesh (fderiv ℝ F) w σ e 1 i μ c) =
          -(∑ μ : Fin (N + 1), glRefWeights N i * glRefWeights N μ *
            contraLinearizedFlux mesh (fderiv ℝ F) w σ e 1 i μ c *
            (Lagrange.basis Finset.univ (glRefNodes N) j).derivative.eval (glRefNodes N μ)) := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        field_simp [hwj]
      have hb1 : ∀ t f : ℝ, glRefWeights N i * glRefWeights N j *
          (f * ((Lagrange.basis Finset.univ (glRefNodes N) i).eval t / glRefWeights N i)) =
          f * glRefWeights N j * (Lagrange.basis Finset.univ (glRefNodes N) i).eval t :=
        fun t f ↦ by field_simp [hwi]
      have hb2 : ∀ t f : ℝ, glRefWeights N i * glRefWeights N j *
          (f * ((Lagrange.basis Finset.univ (glRefNodes N) j).eval t / glRefWeights N j)) =
          f * glRefWeights N i * (Lagrange.basis Finset.univ (glRefNodes N) j).eval t :=
        fun t f ↦ by field_simp [hwj]
      simp only [mul_add]
      rw [hs1, hs2, hb1 1, hb1 (-1), hb2 1, hb2 (-1)]
      ring
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
        (congrArg (· * φ (e, i, j, c)) (hmass i j)).trans (sub_mul _ _ _)
    change (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        glRefWeights N i * glRefWeights N j * mesh.jGeo e i j * _ * φ (e, i, j, c)) - _ + _ = 0
    rw [hsum]
    simp_rw [Finset.sum_sub_distrib]
    ring
  refine ⟨fun h φ ↦ h ▸ hzero φ, fun h ↦ ?_⟩
  ext ⟨e₀, i₀, j₀, c₀⟩
  let φ₀ : GlobalDof nE N m → ℝ := Pi.single (e₀, i₀, j₀, c₀) 1
  have hdiff : dgsemWeakResidual2 mesh F lam w σ wtt φ₀ -
      dgsemWeakResidual2 mesh F lam w σ (dgsemR2 mesh F lam w σ) φ₀ = 0 := by
    rw [h φ₀, hzero φ₀, sub_self]
  have hexpand : dgsemWeakResidual2 mesh F lam w σ wtt φ₀ -
      dgsemWeakResidual2 mesh F lam w σ (dgsemR2 mesh F lam w σ) φ₀ =
      ∑ e : Fin nE, ∑ c : Fin m, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        glRefWeights N i * glRefWeights N j * mesh.jGeo e i j *
          (wtt (e, i, j, c) - dgsemR2 mesh F lam w σ (e, i, j, c)) * φ₀ (e, i, j, c) := by
    dsimp only [dgsemWeakResidual2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show ∀ a b s d : ℝ, a - b + s - (d - b + s) = a - d from fun _ _ _ _ ↦ by ring,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand] at hdiff
  have hsingle : (∑ e : Fin nE, ∑ c : Fin m, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        glRefWeights N i * glRefWeights N j * mesh.jGeo e i j *
          (wtt (e, i, j, c) - dgsemR2 mesh F lam w σ (e, i, j, c)) * φ₀ (e, i, j, c)) =
      glRefWeights N i₀ * glRefWeights N j₀ * mesh.jGeo e₀ i₀ j₀ *
        (wtt (e₀, i₀, j₀, c₀) - dgsemR2 mesh F lam w σ (e₀, i₀, j₀, c₀)) := by
    rw [Finset.sum_eq_single e₀]
    · rw [Finset.sum_eq_single c₀]
      · rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp [φ₀]
          · intro j _ hj; simp [φ₀, hj]
          · simp
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [φ₀, hi]
        · simp
      · intro c _ hc
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [φ₀, hc]
      · simp
    · intro e _ he
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun j _ ↦ ?_
      simp [φ₀, he]
    · simp
  rw [hsingle] at hdiff
  have hpos : 0 < glRefWeights N i₀ * glRefWeights N j₀ * mesh.jGeo e₀ i₀ j₀ :=
    mul_pos (mul_pos (glRefWeights_pos N i₀) (glRefWeights_pos N j₀)) (mesh.jGeo_pos e₀ i₀ j₀)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hpos.ne')

/-- **Constant free-stream preservation on periodic Cartesian meshes**: for any spatially
constant state `w (e, i, j, c) = w₀ c`, `dgsemR1` vanishes identically at every DOF. -/
theorem dgsemR1_cartesian_const_eq_zero {nx ny N m : ℕ} [NeZero nx] [NeZero ny]
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w₀ : Fin m → ℝ) (dof : GlobalDof (nx * ny) N m) :
    dgsemR1 (cartesianQuadMesh2D nx ny N hhx hhy) F lam
      (fun d ↦ w₀ d.2.2.2) dof = 0 := by
  let mesh := cartesianQuadMesh2D nx ny N hhx hhy
  let w : GlobalDof (nx * ny) N m → ℝ := fun d ↦ w₀ d.2.2.2
  have hw_node : ∀ e i j, nodeState w e i j = w₀ := fun _ _ _ ↦ rfl
  have hL : ∀ e dir isPos q, faceLeftState w e dir isPos q = w₀ :=
    fun e dir isPos q ↦ (faceLeftState_const w₀ e dir isPos q).2
  have hR : ∀ e dir isPos q, faceRightState mesh w e dir isPos q = w₀ :=
    fun e dir isPos q ↦ hL _ _ _ _
  have hc0 : ∀ e l j c, contraFlux mesh F w e 0 l j c = (hy / 2) * F w₀ 0 c := by
    intro e l j c
    simp [contraFlux, hw_node, mesh, cartesianQuadMesh2D]
  have hc1 : ∀ e i μ c, contraFlux mesh F w e 1 i μ c = (hx / 2) * F w₀ 1 c := by
    intro e i μ c
    simp [contraFlux, hw_node, mesh, cartesianQuadMesh2D]
  have hfP0 : ∀ e j c,
      dgsemLaxFriedrichs F lam (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
        (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j = (hy / 2) * F w₀ 0 c := by
    intro e j c
    rw [hL, hR, dgsemLaxFriedrichs_consistent]
    simp [mesh, cartesianQuadMesh2D]; ring
  have hfN0 : ∀ e j c,
      dgsemLaxFriedrichs F lam (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
        (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j = -((hy / 2) * F w₀ 0 c) := by
    intro e j c
    rw [hL, hR, dgsemLaxFriedrichs_consistent]
    simp [mesh, cartesianQuadMesh2D]; ring
  have hfP1 : ∀ e i c,
      dgsemLaxFriedrichs F lam (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
        (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i = (hx / 2) * F w₀ 1 c := by
    intro e i c
    rw [hL, hR, dgsemLaxFriedrichs_consistent]
    simp [mesh, cartesianQuadMesh2D]; ring
  have hfN1 : ∀ e i c,
      dgsemLaxFriedrichs F lam (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
        (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i = -((hx / 2) * F w₀ 1 c) := by
    intro e i c
    rw [hL, hR, dgsemLaxFriedrichs_consistent]
    simp [mesh, cartesianQuadMesh2D]; ring
  rcases dof with ⟨e, i, j, c⟩
  dsimp only [dgsemR1]
  change (-(mesh.jGeo e i j)⁻¹) *
      ((∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
          contraFlux mesh F w e 0 l j c) +
       (dgsemLaxFriedrichs F lam (faceLeftState w e 0 true j) (faceRightState mesh w e 0 true j)
          (mesh.normal e 0 true j) c * mesh.surfElem e 0 true j *
          scaledLagrange (glRefNodes N) (glRefWeights N) i 1 +
        dgsemLaxFriedrichs F lam (faceLeftState w e 0 false j) (faceRightState mesh w e 0 false j)
          (mesh.normal e 0 false j) c * mesh.surfElem e 0 false j *
          scaledLagrange (glRefNodes N) (glRefWeights N) i (-1)) +
       (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
          contraFlux mesh F w e 1 i μ c) +
       (dgsemLaxFriedrichs F lam (faceLeftState w e 1 true i) (faceRightState mesh w e 1 true i)
          (mesh.normal e 1 true i) c * mesh.surfElem e 1 true i *
          scaledLagrange (glRefNodes N) (glRefWeights N) j 1 +
        dgsemLaxFriedrichs F lam (faceLeftState w e 1 false i) (faceRightState mesh w e 1 false i)
          (mesh.normal e 1 false i) c * mesh.surfElem e 1 false i *
          scaledLagrange (glRefNodes N) (glRefWeights N) j (-1))) = 0
  simp_rw [hc0, hc1, hfP0, hfN0, hfP1, hfN1]
  have hs1 := sum_collocDiffMatrix_add_boundary_gl N i
  have hs2 := sum_collocDiffMatrix_add_boundary_gl N j
  have h1 : (∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
        ((hy / 2) * F w₀ 0 c)) +
      ((hy / 2) * F w₀ 0 c * scaledLagrange (glRefNodes N) (glRefWeights N) i 1 +
       -((hy / 2) * F w₀ 0 c) * scaledLagrange (glRefNodes N) (glRefWeights N) i (-1)) =
      ((hy / 2) * F w₀ 0 c) *
        (∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l +
          scaledLagrange (glRefNodes N) (glRefWeights N) i 1 -
          scaledLagrange (glRefNodes N) (glRefWeights N) i (-1)) := by
    rw [← Finset.sum_mul]
    ring
  have h2 : (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
        ((hx / 2) * F w₀ 1 c)) +
      ((hx / 2) * F w₀ 1 c * scaledLagrange (glRefNodes N) (glRefWeights N) j 1 +
       -((hx / 2) * F w₀ 1 c) * scaledLagrange (glRefNodes N) (glRefWeights N) j (-1)) =
      ((hx / 2) * F w₀ 1 c) *
        (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ +
          scaledLagrange (glRefNodes N) (glRefWeights N) j 1 -
          scaledLagrange (glRefNodes N) (glRefWeights N) j (-1)) := by
    rw [← Finset.sum_mul]
    ring
  rw [show ∀ a b c d : ℝ, a + b + c + d = (a + b) + (c + d) from fun _ _ _ _ ↦ by ring,
    h1, h2, hs1, hs2, mul_zero, mul_zero, add_zero, mul_zero]

/-! ### Fréchet Derivatives and Structural Identities (`MD-DGSEM.tex`, lines 115–122) -/

/-- Continuous linear map packaging `σ ↦ dgsemLinearizedOp mesh DF lam w σ`. -/
noncomputable def dgsemLinearizedCLM {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (DF : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin 2 → Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ) :
    (GlobalDof nE N m → ℝ) →L[ℝ] (GlobalDof nE N m → ℝ) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := dgsemLinearizedOp mesh DF lam w
       map_add' := fun σ₁ σ₂ ↦ by
         ext ⟨e, i, j, c⟩
         have hL : ∀ dir isPos q,
             faceLeftState (σ₁ + σ₂) e dir isPos q =
               faceLeftState σ₁ e dir isPos q + faceLeftState σ₂ e dir isPos q :=
           fun dir isPos q ↦ (faceLeftStateCLM e dir isPos q).map_add σ₁ σ₂
         have hR : ∀ dir isPos q,
             faceRightState mesh (σ₁ + σ₂) e dir isPos q =
               faceRightState mesh σ₁ e dir isPos q + faceRightState mesh σ₂ e dir isPos q :=
           fun dir isPos q ↦ (faceRightStateCLM mesh e dir isPos q).map_add σ₁ σ₂
         have hcf : ∀ dir ii jj, contraLinearizedFlux mesh DF w (σ₁ + σ₂) e dir ii jj c =
             contraLinearizedFlux mesh DF w σ₁ e dir ii jj c +
             contraLinearizedFlux mesh DF w σ₂ e dir ii jj c := fun dir ii jj ↦ by
           have hs : nodeState (σ₁ + σ₂) e ii jj =
               nodeState σ₁ e ii jj + nodeState σ₂ e ii jj := rfl
           simp only [contraLinearizedFlux, hs, map_add, Pi.add_apply, mul_add,
             Finset.sum_add_distrib]
         have hlf : ∀ dir isPos q,
             dgsemLinearizedFlux DF lam
               (faceLeftState w e dir isPos q) (faceRightState mesh w e dir isPos q)
               (faceLeftState (σ₁ + σ₂) e dir isPos q)
               (faceRightState mesh (σ₁ + σ₂) e dir isPos q)
               (mesh.normal e dir isPos q) c =
             dgsemLinearizedFlux DF lam
               (faceLeftState w e dir isPos q) (faceRightState mesh w e dir isPos q)
               (faceLeftState σ₁ e dir isPos q) (faceRightState mesh σ₁ e dir isPos q)
               (mesh.normal e dir isPos q) c +
             dgsemLinearizedFlux DF lam
               (faceLeftState w e dir isPos q) (faceRightState mesh w e dir isPos q)
               (faceLeftState σ₂ e dir isPos q) (faceRightState mesh σ₂ e dir isPos q)
               (mesh.normal e dir isPos q) c := fun dir isPos q ↦ by
           rw [hL, hR]
           simp only [dgsemLinearizedFlux, Pi.add_apply, map_add]
           have hsub : (faceLeftState σ₁ e dir isPos q + faceLeftState σ₂ e dir isPos q) -
               (faceRightState mesh σ₁ e dir isPos q + faceRightState mesh σ₂ e dir isPos q) =
               (faceLeftState σ₁ e dir isPos q - faceRightState mesh σ₁ e dir isPos q) +
               (faceLeftState σ₂ e dir isPos q - faceRightState mesh σ₂ e dir isPos q) := by abel
           rw [hsub, Matrix.mulVec_add, Pi.add_apply]
           simp_rw [Fin.sum_univ_two]
           ring
         rw [Pi.add_apply]
         unfold dgsemLinearizedOp
         simp only [hcf, hlf, mul_add, Finset.sum_add_distrib]
         ring
       map_smul' := fun a σ ↦ by
         ext ⟨e, i, j, c⟩
         have hL : ∀ dir isPos q,
             faceLeftState (a • σ) e dir isPos q = a • faceLeftState σ e dir isPos q :=
           fun dir isPos q ↦ (faceLeftStateCLM e dir isPos q).map_smul a σ
         have hR : ∀ dir isPos q,
             faceRightState mesh (a • σ) e dir isPos q = a • faceRightState mesh σ e dir isPos q :=
           fun dir isPos q ↦ (faceRightStateCLM mesh e dir isPos q).map_smul a σ
         have hcf : ∀ dir ii jj, contraLinearizedFlux mesh DF w (a • σ) e dir ii jj c =
             a * contraLinearizedFlux mesh DF w σ e dir ii jj c := fun dir ii jj ↦ by
           have hs : nodeState (a • σ) e ii jj = a • nodeState σ e ii jj := rfl
           simp only [contraLinearizedFlux, hs, map_smul, Pi.smul_apply, smul_eq_mul,
             Finset.mul_sum]
           refine Finset.sum_congr rfl fun d _ ↦ by ring
         have hlf : ∀ dir isPos q,
             dgsemLinearizedFlux DF lam
               (faceLeftState w e dir isPos q) (faceRightState mesh w e dir isPos q)
               (faceLeftState (a • σ) e dir isPos q)
               (faceRightState mesh (a • σ) e dir isPos q)
               (mesh.normal e dir isPos q) c =
             a * dgsemLinearizedFlux DF lam
               (faceLeftState w e dir isPos q) (faceRightState mesh w e dir isPos q)
               (faceLeftState σ e dir isPos q) (faceRightState mesh σ e dir isPos q)
               (mesh.normal e dir isPos q) c := fun dir isPos q ↦ by
           rw [hL, hR]
           simp only [dgsemLinearizedFlux, Pi.smul_apply, smul_eq_mul, map_smul]
           have hsub : a • faceLeftState σ e dir isPos q - a • faceRightState mesh σ e dir isPos q =
               a • (faceLeftState σ e dir isPos q - faceRightState mesh σ e dir isPos q) :=
             (smul_sub a _ _).symm
           rw [hsub, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
           simp_rw [Fin.sum_univ_two]
           ring
         rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
         unfold dgsemLinearizedOp
         simp only [hcf, hlf]
         have hs1 : (∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
             (a * contraLinearizedFlux mesh DF w σ e 0 l j c)) =
             a * ∑ l : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) i l *
               contraLinearizedFlux mesh DF w σ e 0 l j c := by
           rw [Finset.mul_sum]
           refine Finset.sum_congr rfl fun l _ ↦ by ring
         have hs2 : (∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
             (a * contraLinearizedFlux mesh DF w σ e 1 i μ c)) =
             a * ∑ μ : Fin (N + 1), collocDiffMatrix (glRefNodes N) (glRefWeights N) j μ *
               contraLinearizedFlux mesh DF w σ e 1 i μ c := by
           rw [Finset.mul_sum]
           refine Finset.sum_congr rfl fun μ _ ↦ by ring
         rw [hs1, hs2]
         ring } :
      (GlobalDof nE N m → ℝ) →ₗ[ℝ] (GlobalDof nE N m → ℝ))

lemma dgsemLinearizedCLM_apply {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (DF : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin 2 → Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ) (w σ : GlobalDof nE N m → ℝ) :
    dgsemLinearizedCLM mesh DF lam w σ = dgsemLinearizedOp mesh DF lam w σ := rfl

/-- Exact Fréchet derivative of `dgsemR1` at `w` equals
`dgsemLinearizedCLM mesh (fderiv ℝ F) lam w` whenever `F` is pointwise differentiable at every
volume node `nodeState w e i j` and face trace `faceLeftState w e dir isPos q` (covering
`faceRightState` via `mesh.partner`). -/
theorem hasFDerivAt_dgsemR1 {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w : GlobalDof nE N m → ℝ)
    (hF_vol : ∀ e i j, DifferentiableAt ℝ F (nodeState w e i j))
    (hF_face : ∀ e dir isPos q, DifferentiableAt ℝ F (faceLeftState w e dir isPos q)) :
    HasFDerivAt (dgsemR1 mesh F lam) (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w) w := by
  have hpi : ∀ dof : GlobalDof nE N m,
      ∃ L : (GlobalDof nE N m → ℝ) →L[ℝ] ℝ,
        HasFDerivAt (fun u ↦ dgsemR1 mesh F lam u dof) L w ∧
          L = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GlobalDof nE N m ↦ ℝ) dof).comp
            (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w) := by
    intro dof
    rcases dof with ⟨e, i, j, c⟩
    let ξ := glRefNodes N
    let ω := glRefWeights N
    let Dhat := collocDiffMatrix ξ ω
    let cfCLM (dir : Fin 2) (ii jj : Fin (N + 1)) : (GlobalDof nE N m → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ contraLinearizedFlux mesh (fderiv ℝ F) w v e dir ii jj c
           map_add' := fun v₁ v₂ ↦ by
             have hs : nodeState (v₁ + v₂) e ii jj =
                 nodeState v₁ e ii jj + nodeState v₂ e ii jj := rfl
             simp only [contraLinearizedFlux, hs, map_add, Pi.add_apply, mul_add,
               Finset.sum_add_distrib]
           map_smul' := fun a v ↦ by
             have hs : nodeState (a • v) e ii jj = a • nodeState v e ii jj := rfl
             simp only [contraLinearizedFlux, hs, map_smul, Pi.smul_apply, smul_eq_mul,
               RingHom.id_apply, Finset.mul_sum]
             refine Finset.sum_congr rfl fun d _ ↦ by ring } :
          (GlobalDof nE N m → ℝ) →ₗ[ℝ] ℝ)
    have hcf : ∀ (dir : Fin 2) (ii jj : Fin (N + 1)),
        HasFDerivAt (fun u ↦ contraFlux mesh F u e dir ii jj c) (cfCLM dir ii jj) w := by
      intro dir ii jj
      have hFc : HasFDerivAt (fun u ↦ F (nodeState u e ii jj))
          ((fderiv ℝ F (nodeState w e ii jj)).comp (nodeStateCLM e ii jj)) w :=
        (hF_vol e ii jj).hasFDerivAt.comp w (hasFDerivAt_nodeState w e ii jj)
      have hFc_comp : ∀ d : Fin 2, HasFDerivAt (fun u ↦ F (nodeState u e ii jj) d c) _ w :=
        fun d ↦
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin m → ℝ)
              d)).hasFDerivAt.comp w hFc)
      have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin 2)))
        (A := fun d u ↦ mesh.metric e dir ii jj d * F (nodeState u e ii jj) d c) fun d _ ↦
          (hFc_comp d).const_mul (mesh.metric e dir ii jj d)
      refine hsum.congr_fderiv ?_
      ext v
      simp [cfCLM, contraLinearizedFlux, nodeStateCLM_apply, Fin.sum_univ_two]
    have hlf : ∀ (dir : Fin 2) (isPos : Bool) (q : Fin (N + 1)),
        HasFDerivAt (fun u ↦ dgsemLaxFriedrichs F lam (faceLeftState u e dir isPos q)
            (faceRightState mesh u e dir isPos q) (mesh.normal e dir isPos q) c)
          (LinearMap.toContinuousLinearMap
            ({ toFun := fun v ↦ dgsemLinearizedFlux (fderiv ℝ F) lam
                (faceLeftState w e dir isPos q) (faceRightState mesh w e dir isPos q)
                (faceLeftState v e dir isPos q) (faceRightState mesh v e dir isPos q)
                (mesh.normal e dir isPos q) c
               map_add' := fun v₁ v₂ ↦ by
                 have h1 : faceLeftState (v₁ + v₂) e dir isPos q =
                     faceLeftState v₁ e dir isPos q + faceLeftState v₂ e dir isPos q :=
                   (faceLeftStateCLM e dir isPos q).map_add v₁ v₂
                 have h2 : faceRightState mesh (v₁ + v₂) e dir isPos q =
                     faceRightState mesh v₁ e dir isPos q +
                       faceRightState mesh v₂ e dir isPos q :=
                   (faceRightStateCLM mesh e dir isPos q).map_add v₁ v₂
                 rw [h1, h2]
                 simp only [dgsemLinearizedFlux, Pi.add_apply, map_add]
                 have hs : (faceLeftState v₁ e dir isPos q + faceLeftState v₂ e dir isPos q) -
                     (faceRightState mesh v₁ e dir isPos q + faceRightState mesh v₂ e dir isPos q) =
                     (faceLeftState v₁ e dir isPos q - faceRightState mesh v₁ e dir isPos q) +
                     (faceLeftState v₂ e dir isPos q - faceRightState mesh v₂ e dir isPos q) := by
                   abel
                 rw [hs, Matrix.mulVec_add, Pi.add_apply]
                 simp_rw [Fin.sum_univ_two]
                 ring
               map_smul' := fun a v ↦ by
                 have h1 : faceLeftState (a • v) e dir isPos q =
                     a • faceLeftState v e dir isPos q :=
                   (faceLeftStateCLM e dir isPos q).map_smul a v
                 have h2 : faceRightState mesh (a • v) e dir isPos q =
                     a • faceRightState mesh v e dir isPos q :=
                   (faceRightStateCLM mesh e dir isPos q).map_smul a v
                 rw [h1, h2]
                 simp only [dgsemLinearizedFlux, Pi.smul_apply, smul_eq_mul,
                   RingHom.id_apply, map_smul]
                 have hs : a • faceLeftState v e dir isPos q -
                     a • faceRightState mesh v e dir isPos q =
                     a • (faceLeftState v e dir isPos q - faceRightState mesh v e dir isPos q) :=
                   (smul_sub a _ _).symm
                 rw [hs, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
                 simp_rw [Fin.sum_univ_two]
                 ring } :
              (GlobalDof nE N m → ℝ) →ₗ[ℝ] ℝ)) w := by
      intro dir isPos q
      have hL := hasFDerivAt_faceLeftState e dir isPos q w
      have hR := hasFDerivAt_faceRightState mesh e dir isPos q w
      have hFL : HasFDerivAt (fun u ↦ F (faceLeftState u e dir isPos q))
          ((fderiv ℝ F (faceLeftState w e dir isPos q)).comp
            (faceLeftStateCLM e dir isPos q)) w :=
        (hF_face e dir isPos q).hasFDerivAt.comp w hL
      let p := mesh.partner e dir isPos q
      have hFR : HasFDerivAt (fun u ↦ F (faceRightState mesh u e dir isPos q))
          ((fderiv ℝ F (faceRightState mesh w e dir isPos q)).comp
            (faceRightStateCLM mesh e dir isPos q)) w :=
        (hF_face p.1 p.2.1 p.2.2.1 p.2.2.2).hasFDerivAt.comp w hR
      have hFLc : ∀ d : Fin 2, HasFDerivAt (fun u ↦ F (faceLeftState u e dir isPos q) d c) _ w :=
        fun d ↦
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin m → ℝ)
              d)).hasFDerivAt.comp w hFL)
      have hFRc :
          ∀ d : Fin 2, HasFDerivAt (fun u ↦ F (faceRightState mesh u e dir isPos q) d c) _ w :=
        fun d ↦
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin m → ℝ)
              d)).hasFDerivAt.comp w hFR)
      have havg := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2)))
        fun d _ ↦ ((hFLc d).fun_add (hFRc d)).mul_const
          (mesh.normal e dir isPos q d)).const_mul (1 / 2 : ℝ)
      let lamCLM : (Fin m → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        ({ toFun := fun v ↦ Matrix.mulVec (lam (mesh.normal e dir isPos q)) v c
           map_add' := fun u₁ u₂ ↦ by rw [Matrix.mulVec_add, Pi.add_apply]
           map_smul' := fun a u ↦ by rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; rfl } :
          (Fin m → ℝ) →ₗ[ℝ] ℝ)
      have hdiss : HasFDerivAt (fun u ↦ Matrix.mulVec (lam (mesh.normal e dir isPos q))
          (faceLeftState u e dir isPos q - faceRightState mesh u e dir isPos q) c)
          (lamCLM.comp (faceLeftStateCLM e dir isPos q - faceRightStateCLM mesh e dir isPos q))
          w :=
        lamCLM.hasFDerivAt.comp w (hL.sub hR)
      refine (havg.fun_add hdiss).congr_fderiv ?_
      ext v
      simp [dgsemLinearizedFlux, lamCLM, faceLeftStateCLM_apply, faceRightStateCLM,
        faceRightState, Matrix.mulVec_sub, Fin.sum_univ_two]
      ring
    have hv1 := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (N + 1))))
      fun l _ ↦ (hcf 0 l j).const_mul (Dhat i l)
    have hv2 := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (N + 1))))
      fun μ _ ↦ (hcf 1 i μ).const_mul (Dhat j μ)
    have hsP1 := ((hlf 0 true j).mul_const (mesh.surfElem e 0 true j)).mul_const
      (scaledLagrange ξ ω i 1)
    have hsN1 := ((hlf 0 false j).mul_const (mesh.surfElem e 0 false j)).mul_const
      (scaledLagrange ξ ω i (-1))
    have hsP2 := ((hlf 1 true i).mul_const (mesh.surfElem e 1 true i)).mul_const
      (scaledLagrange ξ ω j 1)
    have hsN2 := ((hlf 1 false i).mul_const (mesh.surfElem e 1 false i)).mul_const
      (scaledLagrange ξ ω j (-1))
    have htot := (((hv1.fun_add (hsP1.fun_add hsN1)).fun_add hv2).fun_add
      (hsP2.fun_add hsN2)).const_mul (-(mesh.jGeo e i j)⁻¹)
    refine ⟨_, htot, ?_⟩
    ext v
    have hcf_eval : ∀ dir ii jj,
        cfCLM dir ii jj v = contraLinearizedFlux mesh (fderiv ℝ F) w v e dir ii jj c :=
      fun _ _ _ ↦ rfl
    simp only [dgsemLinearizedCLM_apply, dgsemLinearizedOp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_apply, add_apply, sum_apply, hcf_eval,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    dsimp only [ξ, ω, Dhat]
    ring
  choose L hL using hpi
  refine (hasFDerivAt_pi.mpr fun dof ↦ (hL dof).1).congr_fderiv ?_
  ext v dof
  simp only [ContinuousLinearMap.pi_apply, (hL dof).2, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

/-- **Key structural Jacobian identity (`MD-DGSEM.tex`, line 116)**:
Whenever the physical flux `F` is pointwise differentiable at every volume node `nodeState w e i j`
and face trace `faceLeftState w e dir isPos q` (covering `faceRightState` via `mesh.partner`),
`∂R^(2)_h/∂σ(w, σ) = ∂R^(1)_h/∂w(w)`. -/
theorem fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1 {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (F : (Fin m → ℝ) → Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ : GlobalDof nE N m → ℝ)
    (hF_vol : ∀ e i j, DifferentiableAt ℝ F (nodeState w e i j))
    (hF_face : ∀ e dir isPos q, DifferentiableAt ℝ F (faceLeftState w e dir isPos q)) :
    fderiv ℝ (fun s ↦ dgsemR2 mesh F lam w s) σ = fderiv ℝ (dgsemR1 mesh F lam) w := by
  have h2 : HasFDerivAt (fun s ↦ dgsemR2 mesh F lam w s)
      (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w) σ :=
    (dgsemLinearizedCLM mesh (fderiv ℝ F) lam w).hasFDerivAt
  have h1 := hasFDerivAt_dgsemR1 mesh F lam w hF_vol hF_face
  rw [h2.fderiv, h1.fderiv]

/-- **Linear-flux Hessian vanishing (`MD-DGSEM.tex`, line 117)**:
Whenever the physical flux `F` is a continuous linear map `L` (such as linear scalar advection),
`dgsemR2 mesh (fun u ↦ L u) lam w σ` is independent of `w`, `dgsemR2 = dgsemR1`, and hence
`∂R^(2)_h/∂w(w, σ) = 0`. -/
theorem fderiv_dgsemR2_w_eq_zero_of_linear {nE N m : ℕ} (mesh : CurvilinearQuadMesh2D nE N)
    (L : (Fin m → ℝ) →L[ℝ] Fin 2 → (Fin m → ℝ))
    (lam : (Fin 2 → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (w σ : GlobalDof nE N m → ℝ) :
    dgsemR2 mesh (fun u ↦ L u) lam w σ = dgsemR1 mesh (fun u ↦ L u) lam σ ∧
      fderiv ℝ (fun u ↦ dgsemR2 mesh (fun x ↦ L x) lam u σ) w = 0 := by
  have hL : ∀ u : Fin m → ℝ, fderiv ℝ (fun x ↦ L x) u = L := fun u ↦ L.hasFDerivAt.fderiv
  have heq : ∀ u : GlobalDof nE N m → ℝ,
      dgsemR2 mesh (fun x ↦ L x) lam u σ = dgsemR1 mesh (fun x ↦ L x) lam σ := by
    intro u
    ext ⟨e, i, j, c⟩
    simp only [dgsemR2, dgsemLinearizedOp, dgsemR1, contraLinearizedFlux, contraFlux,
      dgsemLinearizedFlux, dgsemLaxFriedrichs, hL]
  refine ⟨heq w, ?_⟩
  rw [show (fun u ↦ dgsemR2 mesh (fun x ↦ L x) lam u σ) =
    fun _ ↦ dgsemR1 mesh (fun x ↦ L x) lam σ from funext heq]
  exact (hasFDerivAt_const _ w).fderiv

end Papers.arxiv_2109_04804
