module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirásek, Emma La Malfa Ribolla,
   Martin Horák, "Efficient formulation of a geometrically nonlinear beam element",
   arXiv:2104.09262v1, https://arxiv.org/abs/2104.09262. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Midpoint Shooting Method and Analytical Jacobian

Formalization in Lean under standard Lean axioms of the co-rotational finite-difference shooting
algorithm, Newton--Raphson left-end force iteration, linearized tangent recurrence, and exact
analytical Jacobi matrix in Section 3.1.1 of Jirásek, La Malfa Ribolla, and Horák, *"Efficient
formulation of a geometrically nonlinear beam element"* (`arXiv:2104.09262v1`).

## Main declarations

* `ShootingNode`, `LeftEndForces`, `ShootingVariation`, `shootingStep`, `shootingScheme`,
  `shootingScheme_x`, `shootingEndMap`, `newtonShootingDelta`, `newtonShootingNext`,
  `newtonShootingDelta_spec`.
* `shootingTangentStep`, `shootingTangentScheme`, `leftEndForceBasis`, `shootingJacobiColumn`,
  `shootingTangentStep_basis_zero_eq`, `shootingJacobiMatrix`, `shootingTangentScheme_linear`,
  `hasDerivAt_shootingScheme`, `hasDerivAt_shootingEndMap`, `hasDerivAt_shootingEndMap_partials`,
  `shootingJacobiColumns_eq_partialDerivs`, `shootingScheme_curved_witness`.

## Source correspondence

Read against `wileyNJD-AMA.tex` (Section 3.1.1, lines 461–558):

* `\label{sec:shoot}`, `\label{e234}`--`\label{e241}` (lines 461–529): `ShootingNode`,
  `LeftEndForces`, `shootingStep`, `shootingScheme`, `shootingScheme_x`, `shootingEndMap`,
  `newtonShootingDelta`, `newtonShootingNext`, `newtonShootingDelta_spec`.
* `\label{e234x}`--`\label{e240y}` (lines 531–558): `ShootingVariation`,
  `shootingTangentStep`, `shootingTangentScheme`, `leftEndForceBasis`, `shootingJacobiColumn`,
  `shootingTangentStep_basis_zero_eq`, `shootingJacobiMatrix`, `shootingTangentScheme_linear`,
  `hasDerivAt_shootingScheme`, `hasDerivAt_shootingEndMap`, `hasDerivAt_shootingEndMap_partials`,
  `shootingJacobiColumns_eq_partialDerivs`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_09262

open Real Matrix

private lemma fin3_cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> decide

/-! ### Shooting Method and Analytical Jacobian -/

/-- Discrete co-rotational kinematic node $(x_i, \varphi_i, u_i, w_i)$ on the shooting grid. -/
@[ext]
structure ShootingNode where
  /-- Undeformed axial coordinate $x_i = i \Delta x$. -/
  x : ℝ
  /-- Sectional rotation $\varphi_i$. -/
  φ : ℝ
  /-- Co-rotational axial centerline displacement $u_i$. -/
  u : ℝ
  /-- Co-rotational transverse centerline displacement $w_i$. -/
  w : ℝ

theorem ShootingNode.ext_def {s₁ s₂ : ShootingNode} :
    s₁ = s₂ ↔ s₁.x = s₂.x ∧ s₁.φ = s₂.φ ∧ s₁.u = s₂.u ∧ s₁.w = s₂.w := ShootingNode.ext_iff

/-- Left-end force and moment triple $\boldsymbol{f}_{ab} = (X_{ab}, Z_{ab}, M_{ab})^T$ in
co-rotational coordinates. -/
@[ext]
structure LeftEndForces where
  /-- Left-end axial-direction force component $X_{ab}$. -/
  X : ℝ
  /-- Left-end transverse-direction force component $Z_{ab}$. -/
  Z : ℝ
  /-- Left-end bending moment $M_{ab}$. -/
  M : ℝ

theorem LeftEndForces.ext_def {f₁ f₂ : LeftEndForces} :
    f₁ = f₂ ↔ f₁.X = f₂.X ∧ f₁.Z = f₂.Z ∧ f₁.M = f₂.M := LeftEndForces.ext_iff

/-- Column-vector representation $(X_{ab}, Z_{ab}, M_{ab})^T$ of `LeftEndForces`. -/
def LeftEndForces.toVec (f : LeftEndForces) : Fin 3 → ℝ | 0 => f.X | 1 => f.Z | 2 => f.M

theorem LeftEndForces.toVec_def (f : LeftEndForces) :
    f.toVec = fun i ↦ match i with | 0 => f.X | 1 => f.Z | 2 => f.M := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

@[simp] theorem LeftEndForces.toVec_zero (f : LeftEndForces) : f.toVec 0 = f.X := rfl
@[simp] theorem LeftEndForces.toVec_one (f : LeftEndForces) : f.toVec 1 = f.Z := rfl
@[simp] theorem LeftEndForces.toVec_two (f : LeftEndForces) : f.toVec 2 = f.M := rfl

/-- Linearized kinematic variation $(\mathrm{d}\varphi_i, \mathrm{d}u_i, \mathrm{d}w_i)$ along
the shooting integration grid. -/
@[ext]
structure ShootingVariation where
  /-- Infinitesimal variation of sectional rotation $\mathrm{d}\varphi_i$. -/
  dφ : ℝ
  /-- Infinitesimal variation of co-rotational axial displacement $\mathrm{d}u_i$. -/
  du : ℝ
  /-- Infinitesimal variation of co-rotational transverse displacement $\mathrm{d}w_i$. -/
  dw : ℝ

theorem ShootingVariation.ext_def {ds₁ ds₂ : ShootingVariation} :
    ds₁ = ds₂ ↔ ds₁.dφ = ds₂.dφ ∧ ds₁.du = ds₂.du ∧ ds₁.dw = ds₂.dw :=
  ShootingVariation.ext_iff

/-- Single explicit midpoint finite-difference shooting step across segment length $\Delta x$. -/
noncomputable def shootingStep (EI EA Δx : ℝ) (f : LeftEndForces) (s : ShootingNode) :
    ShootingNode :=
  let φMid := s.φ + ((-f.M + f.X * s.w - f.Z * (s.x + s.u)) / EI) * (Δx / 2)
  let NMid := -f.X * Real.cos φMid + f.Z * Real.sin φMid
  let uNext := s.u + ((1 + NMid / EA) * Real.cos φMid - 1) * Δx
  let wNext := s.w - (1 + NMid / EA) * Real.sin φMid * Δx
  ⟨s.x + Δx, φMid + ((-f.M + f.X * wNext - f.Z * (s.x + Δx + uNext)) / EI) * (Δx / 2),
    uNext, wNext⟩

theorem shootingStep_def (EI EA Δx : ℝ) (f : LeftEndForces) (s : ShootingNode) :
    shootingStep EI EA Δx f s =
      let φMid := s.φ + ((-f.M + f.X * s.w - f.Z * (s.x + s.u)) / EI) * (Δx / 2)
      let NMid := -f.X * Real.cos φMid + f.Z * Real.sin φMid
      let uNext := s.u + ((1 + NMid / EA) * Real.cos φMid - 1) * Δx
      let wNext := s.w - (1 + NMid / EA) * Real.sin φMid * Δx
      ⟨s.x + Δx, φMid + ((-f.M + f.X * wNext - f.Z * (s.x + Δx + uNext)) / EI) * (Δx / 2),
        uNext, wNext⟩ := rfl

@[simp] theorem shootingStep_x (EI EA Δx : ℝ) (f : LeftEndForces) (s : ShootingNode) :
    (shootingStep EI EA Δx f s).x = s.x + Δx := rfl

theorem shootingStep_u (EI EA Δx : ℝ) (f : LeftEndForces) (s : ShootingNode) :
    (shootingStep EI EA Δx f s).u =
      let φMid := s.φ + ((-f.M + f.X * s.w - f.Z * (s.x + s.u)) / EI) * (Δx / 2)
      s.u + ((1 + (-f.X * Real.cos φMid + f.Z * Real.sin φMid) / EA) * Real.cos φMid - 1) *
        Δx := rfl

theorem shootingStep_w (EI EA Δx : ℝ) (f : LeftEndForces) (s : ShootingNode) :
    (shootingStep EI EA Δx f s).w =
      let φMid := s.φ + ((-f.M + f.X * s.w - f.Z * (s.x + s.u)) / EI) * (Δx / 2)
      s.w - (1 + (-f.X * Real.cos φMid + f.Z * Real.sin φMid) / EA) * Real.sin φMid * Δx := rfl

theorem shootingStep_φ (EI EA Δx : ℝ) (f : LeftEndForces) (s : ShootingNode) :
    (shootingStep EI EA Δx f s).φ =
      let sNext := shootingStep EI EA Δx f s
      let φMid := s.φ + ((-f.M + f.X * s.w - f.Z * (s.x + s.u)) / EI) * (Δx / 2)
      φMid + ((-f.M + f.X * sNext.w - f.Z * (sNext.x + sNext.u)) / EI) * (Δx / 2) := rfl

/-- $N$-segment shooting trajectory on $[0, L]$ starting from $(0, 0, 0, 0)$. -/
noncomputable def shootingScheme (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) : ℕ → ShootingNode
  | 0 => ⟨0, 0, 0, 0⟩
  | i + 1 => shootingStep EI EA (L / (N : ℝ)) f (shootingScheme EI EA L N f i)

theorem shootingScheme_def (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) :
    shootingScheme EI EA L N f = fun i ↦ match i with
      | 0 => ⟨0, 0, 0, 0⟩
      | k + 1 => shootingStep EI EA (L / (N : ℝ)) f (shootingScheme EI EA L N f k) := by
  funext i; induction i <;> rfl

@[simp] theorem shootingScheme_zero (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) :
    shootingScheme EI EA L N f 0 = ⟨0, 0, 0, 0⟩ := rfl
@[simp] theorem shootingScheme_succ (EI EA L : ℝ) (N i : ℕ) (f : LeftEndForces) :
    shootingScheme EI EA L N f (i + 1) =
      shootingStep EI EA (L / (N : ℝ)) f (shootingScheme EI EA L N f i) := rfl

/-- Axial grid coordinate $x_i = i (L / N)$ along the shooting discretization. -/
@[simp] theorem shootingScheme_x (EI EA L : ℝ) (N i : ℕ) (f : LeftEndForces) :
    (shootingScheme EI EA L N f i).x = (i : ℝ) * (L / (N : ℝ)) := by
  induction i with
  | zero => simp
  | succ k ih => rw [shootingScheme_succ, shootingStep_x, ih, Nat.cast_succ]; ring

/-- Shooting end map $\boldsymbol{g}(\boldsymbol{f}_{ab}) = (u_N, w_N, \varphi_N)^T$. -/
noncomputable def shootingEndMap (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) : Fin 3 → ℝ
  | 0 => (shootingScheme EI EA L N f N).u
  | 1 => (shootingScheme EI EA L N f N).w
  | 2 => (shootingScheme EI EA L N f N).φ

theorem shootingEndMap_def (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) :
    shootingEndMap EI EA L N f = fun i ↦ match i with
      | 0 => (shootingScheme EI EA L N f N).u
      | 1 => (shootingScheme EI EA L N f N).w
      | 2 => (shootingScheme EI EA L N f N).φ := by
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

@[simp] theorem shootingEndMap_zero (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) :
    shootingEndMap EI EA L N f 0 = (shootingScheme EI EA L N f N).u := rfl
@[simp] theorem shootingEndMap_one (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) :
    shootingEndMap EI EA L N f 1 = (shootingScheme EI EA L N f N).w := rfl
@[simp] theorem shootingEndMap_two (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) :
    shootingEndMap EI EA L N f 2 = (shootingScheme EI EA L N f N).φ := rfl

/-- Newton--Raphson left-end force increment
$\delta\boldsymbol{f}_{ab}^{(k)} = \boldsymbol{G}^{-1}(\boldsymbol{u}_b - \boldsymbol{g})$. -/
def newtonShootingDelta (G_inv : Matrix (Fin 3) (Fin 3) ℝ) (u_b g_f : Fin 3 → ℝ) : Fin 3 → ℝ :=
  G_inv *ᵥ (u_b - g_f)

theorem newtonShootingDelta_def (G_inv : Matrix (Fin 3) (Fin 3) ℝ) (u_b g_f : Fin 3 → ℝ) :
    newtonShootingDelta G_inv u_b g_f = G_inv *ᵥ (u_b - g_f) := rfl

@[simp] theorem newtonShootingDelta_apply (G_inv : Matrix (Fin 3) (Fin 3) ℝ)
    (u_b g_f : Fin 3 → ℝ) (r : Fin 3) :
    newtonShootingDelta G_inv u_b g_f r = (G_inv *ᵥ (u_b - g_f)) r := rfl

/-- Updated left-end force estimate
$\boldsymbol{f}_{ab}^{(k+1)} = \boldsymbol{f}_{ab}^{(k)} + \delta\boldsymbol{f}_{ab}^{(k)}$. -/
def newtonShootingNext (f : LeftEndForces) (δf : Fin 3 → ℝ) : LeftEndForces :=
  ⟨f.X + δf 0, f.Z + δf 1, f.M + δf 2⟩

theorem newtonShootingNext_def (f : LeftEndForces) (δf : Fin 3 → ℝ) :
    newtonShootingNext f δf = ⟨f.X + δf 0, f.Z + δf 1, f.M + δf 2⟩ := rfl

@[simp] theorem newtonShootingNext_X (f : LeftEndForces) (δf : Fin 3 → ℝ) :
    (newtonShootingNext f δf).X = f.X + δf 0 := rfl
@[simp] theorem newtonShootingNext_Z (f : LeftEndForces) (δf : Fin 3 → ℝ) :
    (newtonShootingNext f δf).Z = f.Z + δf 1 := rfl
@[simp] theorem newtonShootingNext_M (f : LeftEndForces) (δf : Fin 3 → ℝ) :
    (newtonShootingNext f δf).M = f.M + δf 2 := rfl

/-- When the shooting Jacobi matrix $\boldsymbol{G}$ is nonsingular, the Newton--Raphson step
solves $\boldsymbol{G}\,\delta\boldsymbol{f}_{ab} = \boldsymbol{u}_b - \boldsymbol{g}$. -/
theorem newtonShootingDelta_spec (G : Matrix (Fin 3) (Fin 3) ℝ) (u_b g_f : Fin 3 → ℝ)
    (hG : IsUnit G.det) : G *ᵥ newtonShootingDelta G⁻¹ u_b g_f = u_b - g_f := by
  rw [newtonShootingDelta_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG,
    Matrix.one_mulVec]

/-- Linearized tangent shooting step propagating $(\mathrm{d}\varphi, \mathrm{d}u, \mathrm{d}w)$
under left-end force perturbation $\mathrm{d}\boldsymbol{f}_{ab}$. -/
noncomputable def shootingTangentStep (EI EA Δx : ℝ) (f df : LeftEndForces)
    (s : ShootingNode) (ds : ShootingVariation) : ShootingVariation :=
  let φMid := s.φ + ((-f.M + f.X * s.w - f.Z * (s.x + s.u)) / EI) * (Δx / 2)
  let NMid := -f.X * Real.cos φMid + f.Z * Real.sin φMid
  let sNext := shootingStep EI EA Δx f s
  let dφMid := ds.dφ + (Δx / (2 * EI)) *
    (-df.M + df.X * s.w + f.X * ds.dw - df.Z * (s.x + s.u) - f.Z * ds.du)
  let dNMid := -df.X * Real.cos φMid + f.X * Real.sin φMid * dφMid +
    df.Z * Real.sin φMid + f.Z * Real.cos φMid * dφMid
  let duNext := ds.du + (dNMid / EA) * Real.cos φMid * Δx -
    (1 + NMid / EA) * Real.sin φMid * dφMid * Δx
  let dwNext := ds.dw - (dNMid / EA) * Real.sin φMid * Δx -
    (1 + NMid / EA) * Real.cos φMid * dφMid * Δx
  ⟨dφMid + (Δx / (2 * EI)) *
    (-df.M + df.X * sNext.w + f.X * dwNext - df.Z * (sNext.x + sNext.u) - f.Z * duNext),
    duNext, dwNext⟩

theorem shootingTangentStep_def (EI EA Δx : ℝ) (f df : LeftEndForces)
    (s : ShootingNode) (ds : ShootingVariation) :
    shootingTangentStep EI EA Δx f df s ds =
      let φMid := s.φ + ((-f.M + f.X * s.w - f.Z * (s.x + s.u)) / EI) * (Δx / 2)
      let NMid := -f.X * Real.cos φMid + f.Z * Real.sin φMid
      let sNext := shootingStep EI EA Δx f s
      let dφMid := ds.dφ + (Δx / (2 * EI)) *
        (-df.M + df.X * s.w + f.X * ds.dw - df.Z * (s.x + s.u) - f.Z * ds.du)
      let dNMid := -df.X * Real.cos φMid + f.X * Real.sin φMid * dφMid +
        df.Z * Real.sin φMid + f.Z * Real.cos φMid * dφMid
      let duNext := ds.du + (dNMid / EA) * Real.cos φMid * Δx -
        (1 + NMid / EA) * Real.sin φMid * dφMid * Δx
      let dwNext := ds.dw - (dNMid / EA) * Real.sin φMid * Δx -
        (1 + NMid / EA) * Real.cos φMid * dφMid * Δx
      ⟨dφMid + (Δx / (2 * EI)) *
        (-df.M + df.X * sNext.w + f.X * dwNext - df.Z * (sNext.x + sNext.u) - f.Z * duNext),
        duNext, dwNext⟩ := rfl

/-- Linearized $N$-segment tangent shooting recurrence starting from $(0, 0, 0)$. -/
noncomputable def shootingTangentScheme (EI EA L : ℝ) (N : ℕ) (f df : LeftEndForces) :
    ℕ → ShootingVariation
  | 0 => ⟨0, 0, 0⟩
  | i + 1 => shootingTangentStep EI EA (L / (N : ℝ)) f df
      (shootingScheme EI EA L N f i) (shootingTangentScheme EI EA L N f df i)

theorem shootingTangentScheme_def (EI EA L : ℝ) (N : ℕ) (f df : LeftEndForces) :
    shootingTangentScheme EI EA L N f df = fun i ↦ match i with
      | 0 => ⟨0, 0, 0⟩
      | k + 1 => shootingTangentStep EI EA (L / (N : ℝ)) f df
          (shootingScheme EI EA L N f k) (shootingTangentScheme EI EA L N f df k) := by
  funext i; induction i <;> rfl

@[simp] theorem shootingTangentScheme_zero (EI EA L : ℝ) (N : ℕ) (f df : LeftEndForces) :
    shootingTangentScheme EI EA L N f df 0 = ⟨0, 0, 0⟩ := rfl
@[simp] theorem shootingTangentScheme_succ (EI EA L : ℝ) (N i : ℕ) (f df : LeftEndForces) :
    shootingTangentScheme EI EA L N f df (i + 1) = shootingTangentStep EI EA (L / (N : ℝ)) f df
      (shootingScheme EI EA L N f i) (shootingTangentScheme EI EA L N f df i) := rfl

/-- Canonical unit basis perturbations of the left-end force vector $(X_{ab}, Z_{ab}, M_{ab})$. -/
def leftEndForceBasis : Fin 3 → LeftEndForces
  | 0 => ⟨1, 0, 0⟩ | 1 => ⟨0, 1, 0⟩ | 2 => ⟨0, 0, 1⟩

theorem leftEndForceBasis_def : leftEndForceBasis = fun c ↦ match c with
    | 0 => ⟨1, 0, 0⟩ | 1 => ⟨0, 1, 0⟩ | 2 => ⟨0, 0, 1⟩ := by
  funext c; rcases fin3_cases c with rfl | rfl | rfl <;> rfl

@[simp] theorem leftEndForceBasis_zero : leftEndForceBasis 0 = ⟨1, 0, 0⟩ := rfl
@[simp] theorem leftEndForceBasis_one : leftEndForceBasis 1 = ⟨0, 1, 0⟩ := rfl
@[simp] theorem leftEndForceBasis_two : leftEndForceBasis 2 = ⟨0, 0, 1⟩ := rfl

/-- Specializing `shootingTangentStep` to $\mathrm{d}X_{ab} = 1, \mathrm{d}Z_{ab} =
\mathrm{d}M_{ab} = 0$ yields the adapted first-column recurrence. -/
theorem shootingTangentStep_basis_zero_eq (EI EA Δx : ℝ) (f : LeftEndForces)
    (s : ShootingNode) (ds : ShootingVariation) :
    shootingTangentStep EI EA Δx f (leftEndForceBasis 0) s ds =
      let φMid := s.φ + ((-f.M + f.X * s.w - f.Z * (s.x + s.u)) / EI) * (Δx / 2)
      let NMid := -f.X * Real.cos φMid + f.Z * Real.sin φMid
      let sNext := shootingStep EI EA Δx f s
      let dφMid := ds.dφ + (Δx / (2 * EI)) * (s.w + f.X * ds.dw - f.Z * ds.du)
      let dNMid := -Real.cos φMid + f.X * Real.sin φMid * dφMid + f.Z * Real.cos φMid * dφMid
      let duNext := ds.du + (dNMid / EA) * Real.cos φMid * Δx -
        (1 + NMid / EA) * Real.sin φMid * dφMid * Δx
      let dwNext := ds.dw - (dNMid / EA) * Real.sin φMid * Δx -
        (1 + NMid / EA) * Real.cos φMid * dφMid * Δx
      ⟨dφMid + (Δx / (2 * EI)) * (sNext.w + f.X * dwNext - f.Z * duNext), duNext, dwNext⟩ := by
  ext <;> simp [shootingTangentStep_def]

/-- Column $c \in \{0, 1, 2\}$ of the shooting Jacobi matrix, evaluated as
$(\mathrm{d}u_N, \mathrm{d}w_N, \mathrm{d}\varphi_N)^T$ for unit basis perturbation $c$. -/
noncomputable def shootingJacobiColumn (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces)
    (c r : Fin 3) : ℝ :=
  let ds := shootingTangentScheme EI EA L N f (leftEndForceBasis c) N
  match r with | 0 => ds.du | 1 => ds.dw | 2 => ds.dφ

theorem shootingJacobiColumn_def (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) (c : Fin 3) :
    shootingJacobiColumn EI EA L N f c = fun r ↦
      let ds := shootingTangentScheme EI EA L N f (leftEndForceBasis c) N
      match r with | 0 => ds.du | 1 => ds.dw | 2 => ds.dφ := rfl

@[simp] theorem shootingJacobiColumn_zero (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) (c : Fin 3) :
    shootingJacobiColumn EI EA L N f c 0 =
      (shootingTangentScheme EI EA L N f (leftEndForceBasis c) N).du := rfl
@[simp] theorem shootingJacobiColumn_one (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) (c : Fin 3) :
    shootingJacobiColumn EI EA L N f c 1 =
      (shootingTangentScheme EI EA L N f (leftEndForceBasis c) N).dw := rfl
@[simp] theorem shootingJacobiColumn_two (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) (c : Fin 3) :
    shootingJacobiColumn EI EA L N f c 2 =
      (shootingTangentScheme EI EA L N f (leftEndForceBasis c) N).dφ := rfl

/-- Analytical $3 \times 3$ Jacobi matrix $\boldsymbol{G} = \partial \boldsymbol{g} /
\partial \boldsymbol{f}_{ab}$ assembled from the three tangent shooting columns. -/
noncomputable def shootingJacobiMatrix (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦ shootingJacobiColumn EI EA L N f c r

theorem shootingJacobiMatrix_def (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces) :
    shootingJacobiMatrix EI EA L N f =
      Matrix.of fun r c ↦ shootingJacobiColumn EI EA L N f c r := rfl

@[simp] theorem shootingJacobiMatrix_apply (EI EA L : ℝ) (N : ℕ) (f : LeftEndForces)
    (r c : Fin 3) :
    shootingJacobiMatrix EI EA L N f r c = shootingJacobiColumn EI EA L N f c r := rfl

private lemma hasDerivAt_shootingStep {EI EA : ℝ} (hEI : EI ≠ 0) (hEA : EA ≠ 0) (Δx x₀ : ℝ)
    (fCurve : ℝ → LeftEndForces) (df : LeftEndForces)
    (sCurve : ℝ → ShootingNode) (ds : ShootingVariation) (t₀ : ℝ)
    (hx_const : ∀ t, (sCurve t).x = x₀)
    (hX : HasDerivAt (fun t ↦ (fCurve t).X) df.X t₀)
    (hZ : HasDerivAt (fun t ↦ (fCurve t).Z) df.Z t₀)
    (hM : HasDerivAt (fun t ↦ (fCurve t).M) df.M t₀)
    (hφ : HasDerivAt (fun t ↦ (sCurve t).φ) ds.dφ t₀)
    (hu : HasDerivAt (fun t ↦ (sCurve t).u) ds.du t₀)
    (hw : HasDerivAt (fun t ↦ (sCurve t).w) ds.dw t₀) :
    HasDerivAt (fun t ↦ (shootingStep EI EA Δx (fCurve t) (sCurve t)).φ)
      (shootingTangentStep EI EA Δx (fCurve t₀) df (sCurve t₀) ds).dφ t₀ ∧
    HasDerivAt (fun t ↦ (shootingStep EI EA Δx (fCurve t) (sCurve t)).u)
      (shootingTangentStep EI EA Δx (fCurve t₀) df (sCurve t₀) ds).du t₀ ∧
    HasDerivAt (fun t ↦ (shootingStep EI EA Δx (fCurve t) (sCurve t)).w)
      (shootingTangentStep EI EA Δx (fCurve t₀) df (sCurve t₀) ds).dw t₀ := by
  let f₀ := fCurve t₀; let s₀ := sCurve t₀
  let M₀F : ℝ → ℝ := fun t ↦
    -(fCurve t).M + (fCurve t).X * (sCurve t).w - (fCurve t).Z * ((sCurve t).x + (sCurve t).u)
  let φMidF : ℝ → ℝ := fun t ↦ (sCurve t).φ + (M₀F t / EI) * (Δx / 2)
  let NMidF : ℝ → ℝ := fun t ↦
    -(fCurve t).X * Real.cos (φMidF t) + (fCurve t).Z * Real.sin (φMidF t)
  have hx : HasDerivAt (fun t ↦ (sCurve t).x) 0 t₀ := (funext hx_const) ▸ hasDerivAt_const t₀ x₀
  have hxu : HasDerivAt (fun t ↦ (sCurve t).x + (sCurve t).u) ds.du t₀ :=
    (hx.add hu).congr_deriv (zero_add ds.du)
  have hM₀ : HasDerivAt M₀F
      (-df.M + df.X * s₀.w + f₀.X * ds.dw - df.Z * (s₀.x + s₀.u) - f₀.Z * ds.du) t₀ :=
    ((hM.neg.add (hX.mul hw)).sub (hZ.mul hxu)).congr_deriv (by ring)
  let dφMid := ds.dφ + (Δx / (2 * EI)) *
    (-df.M + df.X * s₀.w + f₀.X * ds.dw - df.Z * (s₀.x + s₀.u) - f₀.Z * ds.du)
  have hφMid : HasDerivAt φMidF dφMid t₀ :=
    (hφ.add ((hM₀.div_const EI).mul_const (Δx / 2))).congr_deriv (by dsimp [dφMid]; field_simp)
  let dNMid := -df.X * Real.cos (φMidF t₀) + f₀.X * Real.sin (φMidF t₀) * dφMid +
    df.Z * Real.sin (φMidF t₀) + f₀.Z * Real.cos (φMidF t₀) * dφMid
  have hNMid : HasDerivAt NMidF dNMid t₀ :=
    ((hX.neg.mul hφMid.cos).add (hZ.mul hφMid.sin)).congr_deriv (by dsimp [dNMid]; ring)
  have hStrain : HasDerivAt (fun t ↦ 1 + NMidF t / EA) (dNMid / EA) t₀ :=
    ((hasDerivAt_const t₀ (1 : ℝ)).add (hNMid.div_const EA)).congr_deriv (by field_simp; ring)
  let duNext := ds.du + (dNMid / EA) * Real.cos (φMidF t₀) * Δx -
    (1 + NMidF t₀ / EA) * Real.sin (φMidF t₀) * dφMid * Δx
  let dwNext := ds.dw - (dNMid / EA) * Real.sin (φMidF t₀) * Δx -
    (1 + NMidF t₀ / EA) * Real.cos (φMidF t₀) * dφMid * Δx
  have huNext : HasDerivAt (fun t ↦ (shootingStep EI EA Δx (fCurve t) (sCurve t)).u)
      duNext t₀ := (hu.add (((hStrain.mul hφMid.cos).sub (hasDerivAt_const t₀ (1 : ℝ))).mul_const
        Δx)).congr_deriv (by dsimp [duNext]; ring)
  have hwNext : HasDerivAt (fun t ↦ (shootingStep EI EA Δx (fCurve t) (sCurve t)).w)
      dwNext t₀ := (hw.sub ((hStrain.mul hφMid.sin).mul_const Δx)).congr_deriv
        (by dsimp [dwNext]; ring)
  have hxuNext : HasDerivAt (fun t ↦ (shootingStep EI EA Δx (fCurve t) (sCurve t)).x +
      (shootingStep EI EA Δx (fCurve t) (sCurve t)).u) duNext t₀ :=
    (((hx.add (hasDerivAt_const t₀ Δx)).congr_deriv (add_zero 0)).add huNext).congr_deriv
      (zero_add duNext)
  let sNext := shootingStep EI EA Δx f₀ s₀
  have hM₁ : HasDerivAt
      (fun t ↦ -(fCurve t).M + (fCurve t).X * (shootingStep EI EA Δx (fCurve t) (sCurve t)).w -
        (fCurve t).Z * ((shootingStep EI EA Δx (fCurve t) (sCurve t)).x +
          (shootingStep EI EA Δx (fCurve t) (sCurve t)).u))
      (-df.M + df.X * sNext.w + f₀.X * dwNext - df.Z * (sNext.x + sNext.u) - f₀.Z * duNext) t₀ :=
    ((hM.neg.add (hX.mul hwNext)).sub (hZ.mul hxuNext)).congr_deriv (by ring)
  have hφNext : HasDerivAt (fun t ↦ (shootingStep EI EA Δx (fCurve t) (sCurve t)).φ)
      (dφMid + (Δx / (2 * EI)) *
        (-df.M + df.X * sNext.w + f₀.X * dwNext - df.Z * (sNext.x + sNext.u) - f₀.Z * duNext))
      t₀ := (hφMid.add ((hM₁.div_const EI).mul_const (Δx / 2))).congr_deriv (by field_simp)
  exact ⟨hφNext, huNext, hwNext⟩

/-- Along any differentiable left-end force curve $t \mapsto \boldsymbol{f}_{ab}(t)$ with
derivative $\mathrm{d}\boldsymbol{f}_{ab}$ at $t_0$, the $i$-th node of `shootingScheme` is
differentiable at $t_0$ with exact derivative given by `shootingTangentScheme`. -/
theorem hasDerivAt_shootingScheme {EI EA : ℝ} (hEI : EI ≠ 0) (hEA : EA ≠ 0) (L : ℝ) (N : ℕ)
    (fCurve : ℝ → LeftEndForces) (df : LeftEndForces) (t₀ : ℝ)
    (hX : HasDerivAt (fun t ↦ (fCurve t).X) df.X t₀)
    (hZ : HasDerivAt (fun t ↦ (fCurve t).Z) df.Z t₀)
    (hM : HasDerivAt (fun t ↦ (fCurve t).M) df.M t₀) (i : ℕ) :
    HasDerivAt (fun t ↦ (shootingScheme EI EA L N (fCurve t) i).φ)
      (shootingTangentScheme EI EA L N (fCurve t₀) df i).dφ t₀ ∧
    HasDerivAt (fun t ↦ (shootingScheme EI EA L N (fCurve t) i).u)
      (shootingTangentScheme EI EA L N (fCurve t₀) df i).du t₀ ∧
    HasDerivAt (fun t ↦ (shootingScheme EI EA L N (fCurve t) i).w)
      (shootingTangentScheme EI EA L N (fCurve t₀) df i).dw t₀ := by
  induction i with
  | zero => exact ⟨hasDerivAt_const t₀ 0, hasDerivAt_const t₀ 0, hasDerivAt_const t₀ 0⟩
  | succ k ih =>
    exact hasDerivAt_shootingStep hEI hEA (L / (N : ℝ)) ((k : ℝ) * (L / (N : ℝ)))
      fCurve df (fun t ↦ shootingScheme EI EA L N (fCurve t) k)
      (shootingTangentScheme EI EA L N (fCurve t₀) df k) t₀
      (fun t ↦ shootingScheme_x EI EA L N k (fCurve t)) hX hZ hM ih.1 ih.2.1 ih.2.2

private lemma shootingTangentStep_linear (EI EA Δx : ℝ) (f df : LeftEndForces) (s : ShootingNode)
    (ds₀ ds₁ ds₂ ds : ShootingVariation)
    (hdφ : ds.dφ = df.X * ds₀.dφ + df.Z * ds₁.dφ + df.M * ds₂.dφ)
    (hdu : ds.du = df.X * ds₀.du + df.Z * ds₁.du + df.M * ds₂.du)
    (hdw : ds.dw = df.X * ds₀.dw + df.Z * ds₁.dw + df.M * ds₂.dw) :
    let t₀ := shootingTangentStep EI EA Δx f ⟨1, 0, 0⟩ s ds₀
    let t₁ := shootingTangentStep EI EA Δx f ⟨0, 1, 0⟩ s ds₁
    let t₂ := shootingTangentStep EI EA Δx f ⟨0, 0, 1⟩ s ds₂
    let t := shootingTangentStep EI EA Δx f df s ds
    t.dφ = df.X * t₀.dφ + df.Z * t₁.dφ + df.M * t₂.dφ ∧
    t.du = df.X * t₀.du + df.Z * t₁.du + df.M * t₂.du ∧
    t.dw = df.X * t₀.dw + df.Z * t₁.dw + df.M * t₂.dw := by
  dsimp only [shootingTangentStep]; simp only [neg_zero]
  set φMid := s.φ + ((-f.M + f.X * s.w - f.Z * (s.x + s.u)) / EI) * (Δx / 2)
  set c := Real.cos φMid; set sn := Real.sin φMid
  set fac := 1 + (-f.X * c + f.Z * sn) / EA
  set sNext := shootingStep EI EA Δx f s
  set dφM₀ :=
    ds₀.dφ + Δx / (2 * EI) * (0 + 1 * s.w + f.X * ds₀.dw - 0 * (s.x + s.u) - f.Z * ds₀.du)
  set dφM₁ :=
    ds₁.dφ + Δx / (2 * EI) * (0 + 0 * s.w + f.X * ds₁.dw - 1 * (s.x + s.u) - f.Z * ds₁.du)
  set dφM₂ :=
    ds₂.dφ + Δx / (2 * EI) * (-1 + 0 * s.w + f.X * ds₂.dw - 0 * (s.x + s.u) - f.Z * ds₂.du)
  set dφM :=
    ds.dφ + Δx / (2 * EI) * (-df.M + df.X * s.w + f.X * ds.dw - df.Z * (s.x + s.u) - f.Z * ds.du)
  have hdφM : dφM = df.X * dφM₀ + df.Z * dφM₁ + df.M * dφM₂ := by
    dsimp only [dφM, dφM₀, dφM₁, dφM₂]; rw [hdφ, hdu, hdw]; ring
  set dN₀ := -1 * c + f.X * sn * dφM₀ + 0 * sn + f.Z * c * dφM₀
  set dN₁ := 0 * c + f.X * sn * dφM₁ + 1 * sn + f.Z * c * dφM₁
  set dN₂ := 0 * c + f.X * sn * dφM₂ + 0 * sn + f.Z * c * dφM₂
  set dN := -df.X * c + f.X * sn * dφM + df.Z * sn + f.Z * c * dφM
  have hdN : dN = df.X * dN₀ + df.Z * dN₁ + df.M * dN₂ := by
    dsimp only [dN, dN₀, dN₁, dN₂]; rw [hdφM]; ring
  set du₀ := ds₀.du + dN₀ / EA * c * Δx - fac * sn * dφM₀ * Δx
  set du₁ := ds₁.du + dN₁ / EA * c * Δx - fac * sn * dφM₁ * Δx
  set du₂ := ds₂.du + dN₂ / EA * c * Δx - fac * sn * dφM₂ * Δx
  set du := ds.du + dN / EA * c * Δx - fac * sn * dφM * Δx
  have hduN : du = df.X * du₀ + df.Z * du₁ + df.M * du₂ := by
    dsimp only [du, du₀, du₁, du₂]; rw [hdu, hdN, hdφM]; ring
  set dw₀ := ds₀.dw - dN₀ / EA * sn * Δx - fac * c * dφM₀ * Δx
  set dw₁ := ds₁.dw - dN₁ / EA * sn * Δx - fac * c * dφM₁ * Δx
  set dw₂ := ds₂.dw - dN₂ / EA * sn * Δx - fac * c * dφM₂ * Δx
  set dw := ds.dw - dN / EA * sn * Δx - fac * c * dφM * Δx
  have hdwN : dw = df.X * dw₀ + df.Z * dw₁ + df.M * dw₂ := by
    dsimp only [dw, dw₀, dw₁, dw₂]; rw [hdw, hdN, hdφM]; ring
  refine ⟨?_, hduN, hdwN⟩
  change dφM + Δx / (2 * EI) *
      (-df.M + df.X * sNext.w + f.X * dw - df.Z * (sNext.x + sNext.u) - f.Z * du) =
    df.X * (dφM₀ + Δx / (2 * EI) *
      (0 + 1 * sNext.w + f.X * dw₀ - 0 * (sNext.x + sNext.u) - f.Z * du₀)) +
    df.Z * (dφM₁ + Δx / (2 * EI) *
      (0 + 0 * sNext.w + f.X * dw₁ - 1 * (sNext.x + sNext.u) - f.Z * du₁)) +
    df.M * (dφM₂ + Δx / (2 * EI) *
      (-1 + 0 * sNext.w + f.X * dw₂ - 0 * (sNext.x + sNext.u) - f.Z * du₂))
  rw [hdφM, hduN, hdwN]; ring

/-- Exact linearity of `shootingTangentScheme` in the perturbation `df` across the three basis
vectors `leftEndForceBasis 0`, `leftEndForceBasis 1`, and `leftEndForceBasis 2`. -/
theorem shootingTangentScheme_linear (EI EA L : ℝ) (N : ℕ) (f df : LeftEndForces) (i : ℕ) :
    let ds₀ := shootingTangentScheme EI EA L N f (leftEndForceBasis 0) i
    let ds₁ := shootingTangentScheme EI EA L N f (leftEndForceBasis 1) i
    let ds₂ := shootingTangentScheme EI EA L N f (leftEndForceBasis 2) i
    let ds := shootingTangentScheme EI EA L N f df i
    ds.dφ = df.X * ds₀.dφ + df.Z * ds₁.dφ + df.M * ds₂.dφ ∧
    ds.du = df.X * ds₀.du + df.Z * ds₁.du + df.M * ds₂.du ∧
    ds.dw = df.X * ds₀.dw + df.Z * ds₁.dw + df.M * ds₂.dw := by
  induction i with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ihφ, ihu, ihw⟩
    exact shootingTangentStep_linear EI EA (L / (N : ℝ)) f df (shootingScheme EI EA L N f k)
      (shootingTangentScheme EI EA L N f (leftEndForceBasis 0) k)
      (shootingTangentScheme EI EA L N f (leftEndForceBasis 1) k)
      (shootingTangentScheme EI EA L N f (leftEndForceBasis 2) k)
      (shootingTangentScheme EI EA L N f df k) ihφ ihu ihw

/-- Total derivative of `shootingEndMap` along a differentiable left-end force curve `fCurve`,
expressed as matrix multiplication by `shootingJacobiMatrix`. -/
theorem hasDerivAt_shootingEndMap {EI EA : ℝ} (hEI : EI ≠ 0) (hEA : EA ≠ 0) (L : ℝ) (N : ℕ)
    (fCurve : ℝ → LeftEndForces) (df : LeftEndForces) (t₀ : ℝ)
    (hX : HasDerivAt (fun t ↦ (fCurve t).X) df.X t₀)
    (hZ : HasDerivAt (fun t ↦ (fCurve t).Z) df.Z t₀)
    (hM : HasDerivAt (fun t ↦ (fCurve t).M) df.M t₀) (r : Fin 3) :
    HasDerivAt (fun t ↦ shootingEndMap EI EA L N (fCurve t) r)
      ((shootingJacobiMatrix EI EA L N (fCurve t₀) *ᵥ df.toVec) r) t₀ := by
  have hS := hasDerivAt_shootingScheme hEI hEA L N fCurve df t₀ hX hZ hM N
  have hlin := shootingTangentScheme_linear EI EA L N (fCurve t₀) df N
  rcases fin3_cases r with rfl | rfl | rfl
  · refine hS.2.1.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      shootingJacobiMatrix_apply, shootingJacobiColumn_zero, LeftEndForces.toVec_zero,
      LeftEndForces.toVec_one, LeftEndForces.toVec_two]
    linarith [hlin.2.1]
  · refine hS.2.2.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      shootingJacobiMatrix_apply, shootingJacobiColumn_one, LeftEndForces.toVec_zero,
      LeftEndForces.toVec_one, LeftEndForces.toVec_two]
    linarith [hlin.2.2]
  · refine hS.1.congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue,
      shootingJacobiMatrix_apply, shootingJacobiColumn_two, LeftEndForces.toVec_zero,
      LeftEndForces.toVec_one, LeftEndForces.toVec_two]
    linarith [hlin.1]

/-- The three columns of `shootingJacobiMatrix` are the exact `HasDerivAt` partial derivatives of
`shootingEndMap` with respect to $X_{ab}$, $Z_{ab}$, and $M_{ab}$. -/
theorem hasDerivAt_shootingEndMap_partials {EI EA : ℝ} (hEI : EI ≠ 0) (hEA : EA ≠ 0)
    (L : ℝ) (N : ℕ) (f : LeftEndForces) (r : Fin 3) :
    HasDerivAt (fun X ↦ shootingEndMap EI EA L N ⟨X, f.Z, f.M⟩ r)
      (shootingJacobiMatrix EI EA L N f r 0) f.X ∧
    HasDerivAt (fun Z ↦ shootingEndMap EI EA L N ⟨f.X, Z, f.M⟩ r)
      (shootingJacobiMatrix EI EA L N f r 1) f.Z ∧
    HasDerivAt (fun M ↦ shootingEndMap EI EA L N ⟨f.X, f.Z, M⟩ r)
      (shootingJacobiMatrix EI EA L N f r 2) f.M := by
  have h0 := hasDerivAt_shootingScheme hEI hEA L N (fun X ↦ ⟨X, f.Z, f.M⟩)
    (leftEndForceBasis 0) f.X (hasDerivAt_id f.X) (hasDerivAt_const f.X f.Z)
    (hasDerivAt_const f.X f.M) N
  have h1 := hasDerivAt_shootingScheme hEI hEA L N (fun Z ↦ ⟨f.X, Z, f.M⟩)
    (leftEndForceBasis 1) f.Z (hasDerivAt_const f.Z f.X) (hasDerivAt_id f.Z)
    (hasDerivAt_const f.Z f.M) N
  have h2 := hasDerivAt_shootingScheme hEI hEA L N (fun M ↦ ⟨f.X, f.Z, M⟩)
    (leftEndForceBasis 2) f.M (hasDerivAt_const f.M f.X) (hasDerivAt_const f.M f.Z)
    (hasDerivAt_id f.M) N
  rcases fin3_cases r with rfl | rfl | rfl
  · exact ⟨h0.2.1, h1.2.1, h2.2.1⟩
  · exact ⟨h0.2.2, h1.2.2, h2.2.2⟩
  · exact ⟨h0.1, h1.1, h2.1⟩

/-- Entries of columns $0, 1, 2$ of `shootingJacobiMatrix` equal the partial derivatives of
`shootingEndMap` at $\boldsymbol{f}_{ab}$ with respect to $X_{ab}$, $Z_{ab}$, and $M_{ab}$. -/
theorem shootingJacobiColumns_eq_partialDerivs {EI EA : ℝ} (hEI : EI ≠ 0) (hEA : EA ≠ 0)
    (L : ℝ) (N : ℕ) (f : LeftEndForces) (r : Fin 3) :
    shootingJacobiMatrix EI EA L N f r 0 =
      deriv (fun X ↦ shootingEndMap EI EA L N ⟨X, f.Z, f.M⟩ r) f.X ∧
    shootingJacobiMatrix EI EA L N f r 1 =
      deriv (fun Z ↦ shootingEndMap EI EA L N ⟨f.X, Z, f.M⟩ r) f.Z ∧
    shootingJacobiMatrix EI EA L N f r 2 =
      deriv (fun M ↦ shootingEndMap EI EA L N ⟨f.X, f.Z, M⟩ r) f.M := by
  obtain ⟨h0, h1, h2⟩ := hasDerivAt_shootingEndMap_partials hEI hEA L N f r
  exact ⟨h0.deriv.symm, h1.deriv.symm, h2.deriv.symm⟩


private lemma shootingStep_curved_cone (s : ShootingNode)
    (hφ0 : 0 ≤ s.φ) (hφ1 : s.φ ≤ 1 / 4) (hxu0 : 0 ≤ s.x + s.u) (hxu1 : s.x + s.u ≤ 4)
    (hw0 : -4 ≤ s.w) (hw1 : s.w ≤ 0) :
    let s' := shootingStep 50 4 (5 / 2) ⟨-1, -1, -1⟩ s
    0 < s'.φ ∧ s'.φ ≤ s.φ + 51 / 80 ∧ 0 < s'.x + s'.u ∧ s'.x + s'.u ≤ s.x + s.u + 15 / 4 ∧
      s.w - 15 / 4 ≤ s'.w ∧ s'.w < 0 := by
  dsimp only
  let φMid := s.φ + ((-(-1 : ℝ) + (-1) * s.w - (-1) * (s.x + s.u)) / 50) * ((5 / 2) / 2)
  have hφMid_eq : φMid = s.φ + (1 - s.w + (s.x + s.u)) / 40 := by dsimp [φMid]; ring
  have hcos_pos : 0 < Real.cos φMid :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin_pos : 0 < Real.sin φMid :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_gt_three]⟩
  let st := 1 + (-(-1 : ℝ) * Real.cos φMid + (-1) * Real.sin φMid) / 4
  have hst_lo : 1 / 2 ≤ st := by
    dsimp [st]; linarith [Real.neg_one_le_cos φMid, Real.sin_le_one φMid]
  have hst_hi : st ≤ 3 / 2 := by
    dsimp [st]; linarith [Real.cos_le_one φMid, Real.neg_one_le_sin φMid]
  have hprod_c_pos : 0 < st * Real.cos φMid * (5 / 2) := by positivity
  have hprod_c_hi : st * Real.cos φMid * (5 / 2) ≤ 15 / 4 := by
    linarith [mul_le_mul hst_hi (Real.cos_le_one φMid) hcos_pos.le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hprod_s_pos : 0 < st * Real.sin φMid * (5 / 2) := by positivity
  have hprod_s_hi : st * Real.sin φMid * (5 / 2) ≤ 15 / 4 := by
    linarith [mul_le_mul hst_hi (Real.sin_le_one φMid) hsin_pos.le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  set s' := shootingStep 50 4 (5 / 2) ⟨-1, -1, -1⟩ s
  have hxu' : s'.x + s'.u = s.x + s.u + st * Real.cos φMid * (5 / 2) := by
    change s.x + 5 / 2 + (s.u + (st * Real.cos φMid - 1) * (5 / 2)) = _; ring
  have hw' : s'.w = s.w - st * Real.sin φMid * (5 / 2) := rfl
  have hφ' : s'.φ = φMid + (1 - s'.w + (s'.x + s'.u)) / 40 := by
    change φMid + ((-(-1 : ℝ) + (-1) * s'.w - (-1) * (s'.x + s'.u)) / 50) * ((5 / 2) / 2) = _
    ring
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩


/-- Concrete curved two-segment trajectory witness ($N = 2$, $EI = 50$, $EA = 4$, $L = 5$,
$\boldsymbol{f}_{ab} = (-1, -1, -1)^T$) exhibiting strictly positive right-end rotation
$\varphi_2 > 0$ and strictly negative transverse deflection $w_2 < 0$. -/
theorem shootingScheme_curved_witness :
    0 < (shootingScheme 50 4 5 2 ⟨-1, -1, -1⟩ 2).φ ∧
      (shootingScheme 50 4 5 2 ⟨-1, -1, -1⟩ 2).w < 0 := by
  let f : LeftEndForces := ⟨-1, -1, -1⟩
  have hstep1 := shootingStep_curved_cone ⟨0, 0, 0, 0⟩ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let s₁ := shootingStep 50 4 (5 / 2) f ⟨0, 0, 0, 0⟩
  have hs₁_φ1 : s₁.φ ≤ 1 / 4 := by
    have hφ1 : s₁.φ = 1 / 40 + (1 - s₁.w + (s₁.x + s₁.u)) / 40 := by
      change (0 : ℝ) + ((-(-1 : ℝ) + (-1) * 0 - (-1) * (0 + 0)) / 50) * ((5 / 2) / 2) +
        ((-(-1 : ℝ) + (-1) * s₁.w - (-1) * (s₁.x + s₁.u)) / 50) * ((5 / 2) / 2) = _; ring
    linarith [hstep1.2.2.2.1, hstep1.2.2.2.2.1]
  have hstep2 := shootingStep_curved_cone s₁ hstep1.1.le hs₁_φ1
    hstep1.2.2.1.le (by linarith [hstep1.2.2.2.1]) (by linarith [hstep1.2.2.2.2.1])
    hstep1.2.2.2.2.2.le
  have hs2_eq : shootingScheme 50 4 5 2 f 2 = shootingStep 50 4 (5 / 2) f s₁ := by
    simp [shootingScheme, s₁, f]
  exact ⟨hs2_eq ▸ hstep2.1, hs2_eq ▸ hstep2.2.2.2.2.2⟩

end Papers.arxiv_2104_09262
