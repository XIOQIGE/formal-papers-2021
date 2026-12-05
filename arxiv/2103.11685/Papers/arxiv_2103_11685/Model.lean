module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Eugeniy V. Chizhonkov,
   "Stabilization and blow-up in the relativistic model of cold collisional plasma",
   arXiv:2103.11685, https://arxiv.org/abs/2103.11685, DOI:
   https://doi.org/10.1007/s00033-021-01615-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2103_11685.Kinematics
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Relativistic Cold Collisional Plasma Model, Reductions, and Eulerian Cauchy Problem

This module formalizes the three-dimensional relativistic cold collisional electron
hydrodynamic-Maxwell equations, their planar $x$-polarized one-dimensional reduction, the
dimensionless rescaling equivalence, Gauss charge conservation and density elimination, the
Eulerian $C^1$ and $C^2$ Cauchy problems, the extended spatial derivative PDE system, and
simple-wave initial data for Olga S. Rozanova and Eugeniy V. Chizhonkov, *Stabilization and
blow-up in the relativistic model of cold collisional plasma* (`arXiv:2103.11685`).

## Main declarations

* `Papers.arxiv_2103_11685.IsColdPlasma3DSolution`,
  `Papers.arxiv_2103_11685.IsPlanarColdPlasma1DSolution`,
  `Papers.arxiv_2103_11685.isColdPlasma3DSolution_planar_iff`: three-dimensional relativistic
  cold-plasma Maxwell hydrodynamics, planar $x$-polarized one-dimensional reduction, and their
  equivalence.
* `Papers.arxiv_2103_11685.plasmaFreq`, `Papers.arxiv_2103_11685.plasmaWavenumber`,
  `Papers.arxiv_2103_11685.IsDimensionlessPlasmaSolution`,
  `Papers.arxiv_2103_11685.isPlanarColdPlasma1DSolution_rescale_iff`: dimensionless plasma
  system and plasma-frequency rescaling equivalence.
* `Papers.arxiv_2103_11685.electronDensity`, `Papers.arxiv_2103_11685.gauss_conservation`,
  `Papers.arxiv_2103_11685.isDimensionlessPlasmaSolution_electronDensity_iff`: Gauss charge
  conservation $\partial_\theta (N + \partial_\rho E) = 0$ and reduction to the two-field $(P, E)$
  system via $N = 1 - \partial_\rho E$.
* `Papers.arxiv_2103_11685.IsC1PlasmaSolution`,
  `Papers.arxiv_2103_11685.IsClassicalPlasmaSolution`,
  `Papers.arxiv_2103_11685.IsExtendedDerivativeSolution`,
  `Papers.arxiv_2103_11685.IsClassicalPlasmaSolution.isExtendedDerivativeSolution`: Eulerian $C^1$
  and $C^2$ Cauchy problems and extended derivative PDE system for $Q = \partial_\rho P$,
  $D = \partial_\rho E$.
* `Papers.arxiv_2103_11685.IsSimpleWaveProfile`, `Papers.arxiv_2103_11685.IsSimpleWaveData`,
  `Papers.arxiv_2103_11685.charEnergy_eq_of_isSimpleWaveData_zero`: simple-wave profiles and
  constant characteristic energy of collisionless simple-wave initial data.

## Source correspondence

* Section 2:
  - `\eqref{base1}` -> `Papers.arxiv_2103_11685.IsColdPlasma3DSolution`
  - `\eqref{3gl2}` -> `Papers.arxiv_2103_11685.IsPlanarColdPlasma1DSolution`,
    `Papers.arxiv_2103_11685.isColdPlasma3DSolution_planar_iff`
  - `\eqref{3gl3}` -> `Papers.arxiv_2103_11685.IsDimensionlessPlasmaSolution`,
    `Papers.arxiv_2103_11685.isPlanarColdPlasma1DSolution_rescale_iff`
  - `\eqref{3gl4}` -> `Papers.arxiv_2103_11685.electronDensity`,
    `Papers.arxiv_2103_11685.gauss_conservation`,
    `Papers.arxiv_2103_11685.isDimensionlessPlasmaSolution_electronDensity_iff`
  - `\eqref{u1}`, `\eqref{cd1}` -> `Papers.arxiv_2103_11685.IsC1PlasmaSolution`,
    `Papers.arxiv_2103_11685.IsClassicalPlasmaSolution`
  - `\eqref{du1}`, `\eqref{dcd1}` -> `Papers.arxiv_2103_11685.IsExtendedDerivativeSolution`,
    `Papers.arxiv_2103_11685.IsClassicalPlasmaSolution.isExtendedDerivativeSolution`
  - `\eqref{SW}` -> `Papers.arxiv_2103_11685.IsSimpleWaveProfile`,
    `Papers.arxiv_2103_11685.IsSimpleWaveData`,
    `Papers.arxiv_2103_11685.charEnergy_eq_of_isSimpleWaveData_zero`

## Formalization Notes

None in Section 2; note only the routine typographical symbol $W^2$ for $Q^2$ in the
later numerical restatement `\eqref{peq6}` of `\eqref{du1}` / `\eqref{char1d}`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2103_11685

/-! ### Three-dimensional Maxwell-hydrodynamics, planar reduction, and Gauss reduction -/

/-- Partial derivative with respect to the $i$-th Cartesian coordinate on $\mathbb{R}^3$. -/
def partialCoord3 (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s ↦ f (Function.update x i s)) (x i)

theorem partialCoord3_def (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) :
    partialCoord3 i f = fun x ↦ deriv (fun s ↦ f (Function.update x i s)) (x i) := by rfl

@[simp, grind =]
theorem partialCoord3_apply (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    partialCoord3 i f x = deriv (fun s ↦ f (Function.update x i s)) (x i) := by rfl

/-- Divergence $\mathrm{div}\, F = \sum_{i=0}^2 \partial_{x_i} F_i$ of a vector field on
$\mathbb{R}^3$. -/
def div3 (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, partialCoord3 i (fun y ↦ F y i) x

theorem div3_def (F : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    div3 F = fun x ↦ ∑ i : Fin 3, partialCoord3 i (fun y ↦ F y i) x := by rfl

@[simp, grind =]
theorem div3_apply (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    div3 F x = ∑ i : Fin 3, partialCoord3 i (fun y ↦ F y i) x := by rfl

/-- Curl $\mathrm{rot}\, F$ of a vector field on $\mathbb{R}^3$. -/
def curl3 (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialCoord3 1 (fun y ↦ F y 2) x - partialCoord3 2 (fun y ↦ F y 1) x,
    partialCoord3 2 (fun y ↦ F y 0) x - partialCoord3 0 (fun y ↦ F y 2) x,
    partialCoord3 0 (fun y ↦ F y 1) x - partialCoord3 1 (fun y ↦ F y 0) x]

theorem curl3_def (F : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    curl3 F = fun x ↦
      ![partialCoord3 1 (fun y ↦ F y 2) x - partialCoord3 2 (fun y ↦ F y 1) x,
        partialCoord3 2 (fun y ↦ F y 0) x - partialCoord3 0 (fun y ↦ F y 2) x,
        partialCoord3 0 (fun y ↦ F y 1) x - partialCoord3 1 (fun y ↦ F y 0) x] := by rfl

@[simp, grind =]
theorem curl3_apply (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    curl3 F x =
      ![partialCoord3 1 (fun y ↦ F y 2) x - partialCoord3 2 (fun y ↦ F y 1) x,
        partialCoord3 2 (fun y ↦ F y 0) x - partialCoord3 0 (fun y ↦ F y 2) x,
        partialCoord3 0 (fun y ↦ F y 1) x - partialCoord3 1 (fun y ↦ F y 0) x] := by rfl

/-- Directional advection $((v \cdot \nabla) p)_i$ of a vector field $p$ along $v$ on
$\mathbb{R}^3$. -/
def advect3 (v p : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, v x j * partialCoord3 j (fun y ↦ p y i) x

theorem advect3_def (v p : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    advect3 v p = fun x i ↦ ∑ j : Fin 3, v x j * partialCoord3 j (fun y ↦ p y i) x := by rfl

@[simp, grind =]
theorem advect3_apply (v p : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    advect3 v p x i = ∑ j : Fin 3, v x j * partialCoord3 j (fun y ↦ p y i) x := by rfl

/-- Euclidean cross product $[u \times w]$ on $\mathbb{R}^3$. -/
def cross3 (u w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]

theorem cross3_def : cross3 = fun u w ↦
    ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0] := by rfl

@[simp, grind =]
theorem cross3_apply (u w : Fin 3 → ℝ) :
    cross3 u w =
      ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0] := by rfl

/-- Squared Euclidean norm $|u|^2 = \sum_{i=0}^2 u_i^2$ on $\mathbb{R}^3$. -/
def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i ^ 2

theorem normSq3_def : normSq3 = fun u ↦ ∑ i : Fin 3, u i ^ 2 := by rfl

@[simp, grind =]
theorem normSq3_apply (u : Fin 3 → ℝ) : normSq3 u = ∑ i : Fin 3, u i ^ 2 := by rfl

/-- Dimensional three-dimensional Lorentz factor $\gamma = \sqrt{1 + |p|^2 / (m^2 c^2)}$. -/
def lorentzGamma3D (mMass cLight : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  √(1 + normSq3 p / (mMass ^ 2 * cLight ^ 2))

theorem lorentzGamma3D_def (mMass cLight : ℝ) :
    lorentzGamma3D mMass cLight = fun p ↦ √(1 + normSq3 p / (mMass ^ 2 * cLight ^ 2)) := by rfl

@[simp, grind =]
theorem lorentzGamma3D_apply (mMass cLight : ℝ) (p : Fin 3 → ℝ) :
    lorentzGamma3D mMass cLight p = √(1 + normSq3 p / (mMass ^ 2 * cLight ^ 2)) := by rfl

/-- Dimensional three-dimensional relativistic electron velocity $v = p / (m \gamma)$. -/
def relVelocity3D (mMass cLight : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  p i / (mMass * lorentzGamma3D mMass cLight p)

theorem relVelocity3D_def (mMass cLight : ℝ) :
    relVelocity3D mMass cLight =
      fun p i ↦ p i / (mMass * lorentzGamma3D mMass cLight p) := by rfl

@[simp, grind =]
theorem relVelocity3D_apply (mMass cLight : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    relVelocity3D mMass cLight p i =
      p i / (mMass * lorentzGamma3D mMass cLight p) := by rfl

/-- Embedding of a scalar $x$-component into an $x$-polarized vector $(a, 0, 0) \in \mathbb{R}^3$.
-/
def planarVec3 (a : ℝ) : Fin 3 → ℝ :=
  ![a, 0, 0]

theorem planarVec3_def : planarVec3 = fun a ↦ ![a, 0, 0] := by rfl

@[simp, grind =]
theorem planarVec3_apply (a : ℝ) : planarVec3 a = ![a, 0, 0] := by rfl

/-- Classical solution predicate for the three-dimensional relativistic cold collisional electron
hydrodynamic-Maxwell system on $\mathbb{R}^3 \times S$. -/
def IsColdPlasma3DSolution (eCharge mMass cLight nuEi : ℝ) (S : Set ℝ)
    (n : (Fin 3 → ℝ) × ℝ → ℝ) (p E B : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) : Prop :=
  ∀ (x : Fin 3 → ℝ), ∀ t ∈ S,
    (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ n (Function.update x j s, t)) (x j)) ∧
    (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ p (Function.update x j s, t) i) (x j)) ∧
    (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ E (Function.update x j s, t) i) (x j)) ∧
    (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ B (Function.update x j s, t) i) (x j)) ∧
    HasDerivWithinAt (fun τ ↦ n (x, τ))
      (-div3 (fun y j ↦ n (y, t) * relVelocity3D mMass cLight (p (y, t)) j) x) S t ∧
    (∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ p (x, τ) i)
      (-advect3 (fun y ↦ relVelocity3D mMass cLight (p (y, t))) (fun y ↦ p (y, t)) x i +
        eCharge * (E (x, t) i +
          (1 / cLight) * cross3 (relVelocity3D mMass cLight (p (x, t))) (B (x, t)) i) -
        nuEi * p (x, t) i) S t) ∧
    (∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ E (x, τ) i)
      (-4 * Real.pi * eCharge * n (x, t) * relVelocity3D mMass cLight (p (x, t)) i +
        cLight * curl3 (fun y ↦ B (y, t)) x i) S t) ∧
    (∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ B (x, τ) i)
      (-cLight * curl3 (fun y ↦ E (y, t)) x i) S t) ∧
    div3 (fun y ↦ B (y, t)) x = 0

theorem isColdPlasma3DSolution_def (eCharge mMass cLight nuEi : ℝ) (S : Set ℝ)
    (n : (Fin 3 → ℝ) × ℝ → ℝ) (p E B : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) :
    IsColdPlasma3DSolution eCharge mMass cLight nuEi S n p E B =
      ∀ (x : Fin 3 → ℝ), ∀ t ∈ S,
        (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ n (Function.update x j s, t)) (x j)) ∧
        (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ p (Function.update x j s, t) i) (x j)) ∧
        (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ E (Function.update x j s, t) i) (x j)) ∧
        (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ B (Function.update x j s, t) i) (x j)) ∧
        HasDerivWithinAt (fun τ ↦ n (x, τ))
          (-div3 (fun y j ↦ n (y, t) * relVelocity3D mMass cLight (p (y, t)) j) x) S t ∧
        (∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ p (x, τ) i)
          (-advect3 (fun y ↦ relVelocity3D mMass cLight (p (y, t))) (fun y ↦ p (y, t)) x i +
            eCharge * (E (x, t) i +
              (1 / cLight) * cross3 (relVelocity3D mMass cLight (p (x, t))) (B (x, t)) i) -
            nuEi * p (x, t) i) S t) ∧
        (∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ E (x, τ) i)
          (-4 * Real.pi * eCharge * n (x, t) * relVelocity3D mMass cLight (p (x, t)) i +
            cLight * curl3 (fun y ↦ B (y, t)) x i) S t) ∧
        (∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ B (x, τ) i)
          (-cLight * curl3 (fun y ↦ E (y, t)) x i) S t) ∧
        div3 (fun y ↦ B (y, t)) x = 0 := by rfl

@[grind =]
theorem isColdPlasma3DSolution_iff (eCharge mMass cLight nuEi : ℝ) (S : Set ℝ)
    (n : (Fin 3 → ℝ) × ℝ → ℝ) (p E B : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ) :
    IsColdPlasma3DSolution eCharge mMass cLight nuEi S n p E B ↔
      ∀ (x : Fin 3 → ℝ), ∀ t ∈ S,
        (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ n (Function.update x j s, t)) (x j)) ∧
        (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ p (Function.update x j s, t) i) (x j)) ∧
        (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ E (Function.update x j s, t) i) (x j)) ∧
        (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ B (Function.update x j s, t) i) (x j)) ∧
        HasDerivWithinAt (fun τ ↦ n (x, τ))
          (-div3 (fun y j ↦ n (y, t) * relVelocity3D mMass cLight (p (y, t)) j) x) S t ∧
        (∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ p (x, τ) i)
          (-advect3 (fun y ↦ relVelocity3D mMass cLight (p (y, t))) (fun y ↦ p (y, t)) x i +
            eCharge * (E (x, t) i +
              (1 / cLight) * cross3 (relVelocity3D mMass cLight (p (x, t))) (B (x, t)) i) -
            nuEi * p (x, t) i) S t) ∧
        (∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ E (x, τ) i)
          (-4 * Real.pi * eCharge * n (x, t) * relVelocity3D mMass cLight (p (x, t)) i +
            cLight * curl3 (fun y ↦ B (y, t)) x i) S t) ∧
        (∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ B (x, τ) i)
          (-cLight * curl3 (fun y ↦ E (y, t)) x i) S t) ∧
        div3 (fun y ↦ B (y, t)) x = 0 := by rfl

/-- Dimensional planar one-dimensional cold collisional plasma system on $\mathbb{R} \times S$ for
scalar density $n$, longitudinal momentum $p_x$, and longitudinal electric field $E_x$. -/
def IsPlanarColdPlasma1DSolution (eCharge mMass cLight nuEi : ℝ) (S : Set ℝ)
    (n pX eX : ℝ × ℝ → ℝ) : Prop :=
  ∀ (x : ℝ), ∀ t ∈ S,
    DifferentiableAt ℝ (fun s ↦ n (s, t)) x ∧
    DifferentiableAt ℝ (fun s ↦ pX (s, t)) x ∧
    DifferentiableAt ℝ (fun s ↦ eX (s, t)) x ∧
    HasDerivWithinAt (fun τ ↦ n (x, τ))
      (-partialRho
        (fun q ↦ n q * (pX q / (mMass * √(1 + pX q ^ 2 / (mMass ^ 2 * cLight ^ 2))))) x t)
      S t ∧
    HasDerivWithinAt (fun τ ↦ pX (x, τ))
      (-(pX (x, t) / (mMass * √(1 + pX (x, t) ^ 2 / (mMass ^ 2 * cLight ^ 2)))) *
          partialRho pX x t +
        eCharge * eX (x, t) - nuEi * pX (x, t)) S t ∧
    HasDerivWithinAt (fun τ ↦ eX (x, τ))
      (-4 * Real.pi * eCharge * n (x, t) *
        (pX (x, t) / (mMass * √(1 + pX (x, t) ^ 2 / (mMass ^ 2 * cLight ^ 2))))) S t

theorem isPlanarColdPlasma1DSolution_def (eCharge mMass cLight nuEi : ℝ) (S : Set ℝ)
    (n pX eX : ℝ × ℝ → ℝ) :
    IsPlanarColdPlasma1DSolution eCharge mMass cLight nuEi S n pX eX =
      ∀ (x : ℝ), ∀ t ∈ S,
        DifferentiableAt ℝ (fun s ↦ n (s, t)) x ∧
        DifferentiableAt ℝ (fun s ↦ pX (s, t)) x ∧
        DifferentiableAt ℝ (fun s ↦ eX (s, t)) x ∧
        HasDerivWithinAt (fun τ ↦ n (x, τ))
          (-partialRho
            (fun q ↦ n q * (pX q / (mMass * √(1 + pX q ^ 2 / (mMass ^ 2 * cLight ^ 2))))) x t)
          S t ∧
        HasDerivWithinAt (fun τ ↦ pX (x, τ))
          (-(pX (x, t) / (mMass * √(1 + pX (x, t) ^ 2 / (mMass ^ 2 * cLight ^ 2)))) *
              partialRho pX x t +
            eCharge * eX (x, t) - nuEi * pX (x, t)) S t ∧
        HasDerivWithinAt (fun τ ↦ eX (x, τ))
          (-4 * Real.pi * eCharge * n (x, t) *
            (pX (x, t) / (mMass * √(1 + pX (x, t) ^ 2 / (mMass ^ 2 * cLight ^ 2))))) S t := by rfl

@[grind =]
theorem isPlanarColdPlasma1DSolution_iff (eCharge mMass cLight nuEi : ℝ) (S : Set ℝ)
    (n pX eX : ℝ × ℝ → ℝ) :
    IsPlanarColdPlasma1DSolution eCharge mMass cLight nuEi S n pX eX ↔
      ∀ (x : ℝ), ∀ t ∈ S,
        DifferentiableAt ℝ (fun s ↦ n (s, t)) x ∧
        DifferentiableAt ℝ (fun s ↦ pX (s, t)) x ∧
        DifferentiableAt ℝ (fun s ↦ eX (s, t)) x ∧
        HasDerivWithinAt (fun τ ↦ n (x, τ))
          (-partialRho
            (fun q ↦ n q * (pX q / (mMass * √(1 + pX q ^ 2 / (mMass ^ 2 * cLight ^ 2))))) x t)
          S t ∧
        HasDerivWithinAt (fun τ ↦ pX (x, τ))
          (-(pX (x, t) / (mMass * √(1 + pX (x, t) ^ 2 / (mMass ^ 2 * cLight ^ 2)))) *
              partialRho pX x t +
            eCharge * eX (x, t) - nuEi * pX (x, t)) S t ∧
        HasDerivWithinAt (fun τ ↦ eX (x, τ))
          (-4 * Real.pi * eCharge * n (x, t) *
            (pX (x, t) / (mMass * √(1 + pX (x, t) ^ 2 / (mMass ^ 2 * cLight ^ 2))))) S t := by rfl

/-- Planar $x$-polarized fields independent of $(y, z)$ with vanishing magnetic field $B = 0$
satisfy the three-dimensional cold-plasma Maxwell system if and only if their longitudinal profiles
satisfy the one-dimensional planar system. -/
theorem isColdPlasma3DSolution_planar_iff (eCharge mMass cLight nuEi : ℝ) (S : Set ℝ)
    (n pX eX : ℝ × ℝ → ℝ) :
    IsColdPlasma3DSolution eCharge mMass cLight nuEi S
      (fun qt ↦ n (qt.1 0, qt.2))
      (fun qt ↦ planarVec3 (pX (qt.1 0, qt.2)))
      (fun qt ↦ planarVec3 (eX (qt.1 0, qt.2)))
      (fun _ ↦ 0) ↔
    IsPlanarColdPlasma1DSolution eCharge mMass cLight nuEi S n pX eX := by
  have hnorm (a : ℝ) : ∑ i : Fin 3, (![a, 0, 0] : Fin 3 → ℝ) i ^ 2 = a ^ 2 := by
    simp [Fin.sum_univ_three]
  rw [isColdPlasma3DSolution_iff, isPlanarColdPlasma1DSolution_iff]
  constructor
  · intro h3 x t ht
    let x3 : Fin 3 → ℝ := ![x, 0, 0]
    obtain ⟨hdn, hdp, hde, _, hnt, hpt, het, _, _⟩ := h3 x3 t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [x3, Function.update] using hdn 0
    · simpa [x3, planarVec3_apply, Function.update] using hdp 0 0
    · simpa [x3, planarVec3_apply, Function.update] using hde 0 0
    · simpa [div3_apply, Fin.sum_univ_three, partialCoord3_apply, relVelocity3D_apply,
        lorentzGamma3D_apply, normSq3_apply, hnorm, planarVec3_apply, x3] using hnt
    · simpa [advect3_apply, Fin.sum_univ_three, partialCoord3_apply, relVelocity3D_apply,
        lorentzGamma3D_apply, normSq3_apply, hnorm, planarVec3_apply, cross3_apply, x3] using hpt 0
    · simpa [curl3_apply, partialCoord3_apply, relVelocity3D_apply, lorentzGamma3D_apply,
        normSq3_apply, hnorm, planarVec3_apply, x3] using het 0
  · intro h1 x t ht
    obtain ⟨hdn, hdp, hde, hnt, hpt, het⟩ := h1 (x 0) t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · simpa only [Fin.zero_eta, Fin.isValue, Function.update_self] using hdn
      · simp [Function.update_of_ne]
      · simp [Function.update_of_ne]
    · intro i j
      fin_cases i <;> fin_cases j
      · simpa only [Fin.zero_eta, Fin.isValue, Function.update_self, planarVec3_apply,
          Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero] using hdp
      all_goals simp [planarVec3_apply, Function.update_of_ne]
    · intro i j
      fin_cases i <;> fin_cases j
      · simpa only [Fin.zero_eta, Fin.isValue, Function.update_self, planarVec3_apply,
          Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero] using hde
      all_goals simp [planarVec3_apply, Function.update_of_ne]
    · intro _ _; simp
    · simpa [div3_apply, Fin.sum_univ_three, partialCoord3_apply, relVelocity3D_apply,
        lorentzGamma3D_apply, normSq3_apply, hnorm, planarVec3_apply] using hnt
    · intro i
      fin_cases i
      · simpa [advect3_apply, Fin.sum_univ_three, partialCoord3_apply, relVelocity3D_apply,
          lorentzGamma3D_apply, normSq3_apply, hnorm, planarVec3_apply, cross3_apply] using hpt
      · simpa [advect3_apply, Fin.sum_univ_three, partialCoord3_apply, relVelocity3D_apply,
          planarVec3_apply, cross3_apply] using hasDerivWithinAt_const t S (0 : ℝ)
      · simpa [advect3_apply, Fin.sum_univ_three, partialCoord3_apply, relVelocity3D_apply,
          planarVec3_apply, cross3_apply] using hasDerivWithinAt_const t S (0 : ℝ)
    · intro i
      fin_cases i
      · simpa [curl3_apply, partialCoord3_apply, relVelocity3D_apply, lorentzGamma3D_apply,
          normSq3_apply, hnorm, planarVec3_apply] using het
      · simpa [curl3_apply, partialCoord3_apply, relVelocity3D_apply, planarVec3_apply] using
          hasDerivWithinAt_const t S (0 : ℝ)
      · simpa [curl3_apply, partialCoord3_apply, relVelocity3D_apply, planarVec3_apply] using
          hasDerivWithinAt_const t S (0 : ℝ)
    · intro i
      fin_cases i <;>
        simpa [curl3_apply, partialCoord3_apply, planarVec3_apply] using
          hasDerivWithinAt_const t S (0 : ℝ)
    · simp [div3_apply, partialCoord3_apply]

/-- Electron plasma frequency $\omega_p = \sqrt{4 \pi e^2 n_0 / m}$. -/
def plasmaFreq (eCharge mMass n0 : ℝ) : ℝ :=
  √(4 * Real.pi * eCharge ^ 2 * n0 / mMass)

theorem plasmaFreq_def (eCharge mMass n0 : ℝ) :
    plasmaFreq eCharge mMass n0 = √(4 * Real.pi * eCharge ^ 2 * n0 / mMass) := by rfl

@[simp, grind =]
theorem plasmaFreq_apply (eCharge mMass n0 : ℝ) :
    plasmaFreq eCharge mMass n0 = √(4 * Real.pi * eCharge ^ 2 * n0 / mMass) := by rfl

/-- Plasma wavenumber $k_p = \omega_p / c$. -/
def plasmaWavenumber (eCharge mMass cLight n0 : ℝ) : ℝ :=
  plasmaFreq eCharge mMass n0 / cLight

theorem plasmaWavenumber_def (eCharge mMass cLight n0 : ℝ) :
    plasmaWavenumber eCharge mMass cLight n0 = plasmaFreq eCharge mMass n0 / cLight := by rfl

@[simp, grind =]
theorem plasmaWavenumber_apply (eCharge mMass cLight n0 : ℝ) :
    plasmaWavenumber eCharge mMass cLight n0 = plasmaFreq eCharge mMass n0 / cLight := by rfl

/-- Dimensionless one-dimensional cold collisional plasma system in coordinates $(\rho, \theta)$
for electron density $N$, momentum $P$, and electric field $E$. -/
def IsDimensionlessPlasmaSolution (ν : ℝ) (S : Set ℝ) (N P E : ℝ × ℝ → ℝ) : Prop :=
  ∀ (ρ : ℝ), ∀ θ ∈ S,
    DifferentiableAt ℝ (fun r ↦ N (r, θ)) ρ ∧
    DifferentiableAt ℝ (fun r ↦ P (r, θ)) ρ ∧
    DifferentiableAt ℝ (fun r ↦ E (r, θ)) ρ ∧
    HasDerivWithinAt (fun t ↦ N (ρ, t))
      (-partialRho (fun q ↦ N q * relVelocity (P q)) ρ θ) S θ ∧
    HasDerivWithinAt (fun t ↦ P (ρ, t))
      (-relVelocity (P (ρ, θ)) * partialRho P ρ θ - E (ρ, θ) - ν * P (ρ, θ)) S θ ∧
    HasDerivWithinAt (fun t ↦ E (ρ, t)) (N (ρ, θ) * relVelocity (P (ρ, θ))) S θ

theorem isDimensionlessPlasmaSolution_def (ν : ℝ) (S : Set ℝ) (N P E : ℝ × ℝ → ℝ) :
    IsDimensionlessPlasmaSolution ν S N P E =
      ∀ (ρ : ℝ), ∀ θ ∈ S,
        DifferentiableAt ℝ (fun r ↦ N (r, θ)) ρ ∧
        DifferentiableAt ℝ (fun r ↦ P (r, θ)) ρ ∧
        DifferentiableAt ℝ (fun r ↦ E (r, θ)) ρ ∧
        HasDerivWithinAt (fun t ↦ N (ρ, t))
          (-partialRho (fun q ↦ N q * relVelocity (P q)) ρ θ) S θ ∧
        HasDerivWithinAt (fun t ↦ P (ρ, t))
          (-relVelocity (P (ρ, θ)) * partialRho P ρ θ - E (ρ, θ) - ν * P (ρ, θ)) S θ ∧
        HasDerivWithinAt (fun t ↦ E (ρ, t)) (N (ρ, θ) * relVelocity (P (ρ, θ))) S θ := by rfl

@[grind =]
theorem isDimensionlessPlasmaSolution_iff (ν : ℝ) (S : Set ℝ) (N P E : ℝ × ℝ → ℝ) :
    IsDimensionlessPlasmaSolution ν S N P E ↔
      ∀ (ρ : ℝ), ∀ θ ∈ S,
        DifferentiableAt ℝ (fun r ↦ N (r, θ)) ρ ∧
        DifferentiableAt ℝ (fun r ↦ P (r, θ)) ρ ∧
        DifferentiableAt ℝ (fun r ↦ E (r, θ)) ρ ∧
        HasDerivWithinAt (fun t ↦ N (ρ, t))
          (-partialRho (fun q ↦ N q * relVelocity (P q)) ρ θ) S θ ∧
        HasDerivWithinAt (fun t ↦ P (ρ, t))
          (-relVelocity (P (ρ, θ)) * partialRho P ρ θ - E (ρ, θ) - ν * P (ρ, θ)) S θ ∧
        HasDerivWithinAt (fun t ↦ E (ρ, t)) (N (ρ, θ) * relVelocity (P (ρ, θ))) S θ := by rfl

/-- Exact equivalence between the dimensional planar cold-plasma system and the dimensionless
system under the plasma-frequency rescaling $\rho = k_p x$, $\theta = \omega_p t$, $N = n / n_0$,
$P = p_x / (m c)$, $E = -e E_x / (m c \omega_p)$, and $\nu_{ei} = \omega_p \nu$. -/
theorem isPlanarColdPlasma1DSolution_rescale_iff {eCharge mMass cLight n0 ν : ℝ}
    (he : eCharge < 0) (hm : 0 < mMass) (hc : 0 < cLight) (hn0 : 0 < n0)
    (S : Set ℝ) (N P E : ℝ × ℝ → ℝ) :
    let ωp := plasmaFreq eCharge mMass n0
    let kp := plasmaWavenumber eCharge mMass cLight n0
    IsPlanarColdPlasma1DSolution eCharge mMass cLight (ωp * ν) ((fun t ↦ ωp * t) ⁻¹' S)
      (fun xt ↦ n0 * N (kp * xt.1, ωp * xt.2))
      (fun xt ↦ mMass * cLight * P (kp * xt.1, ωp * xt.2))
      (fun xt ↦ -(mMass * cLight * ωp / eCharge) * E (kp * xt.1, ωp * xt.2)) ↔
    IsDimensionlessPlasmaSolution ν S N P E := by
  intro ωp kp
  rw [isPlanarColdPlasma1DSolution_iff, isDimensionlessPlasmaSolution_iff]
  have he0 : eCharge ≠ 0 := he.ne
  have hωpos : 0 < ωp := by
    dsimp [ωp]
    rw [plasmaFreq_apply]
    exact Real.sqrt_pos.2
      (div_pos (mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero he0)) hn0) hm)
  have hωsq : ωp ^ 2 = 4 * Real.pi * eCharge ^ 2 * n0 / mMass := by
    dsimp [ωp]
    rw [plasmaFreq_apply, Real.sq_sqrt (by positivity)]
  have hkpos : 0 < kp := div_pos hωpos hc
  have hck : cLight * kp = ωp := by
    dsimp [kp]
    rw [plasmaWavenumber_apply]
    exact mul_div_cancel₀ ωp hc.ne'
  have hv_eq (r t : ℝ) :
      (mMass * cLight * P (r, t)) /
          (mMass * √(1 + (mMass * cLight * P (r, t)) ^ 2 / (mMass ^ 2 * cLight ^ 2))) =
        cLight * relVelocity (P (r, t)) := by
    have hsq : (mMass * cLight * P (r, t)) ^ 2 / (mMass ^ 2 * cLight ^ 2) = P (r, t) ^ 2 := by
      field_simp [hm.ne', hc.ne']
    rw [hsq, relVelocity_apply]
    field_simp [hm.ne']
  have hscale_deriv (f : ℝ → ℝ) (a x : ℝ) (ha : a ≠ 0) :
      deriv (fun s ↦ f (a * s)) x = a * deriv f (a * x) := by
    by_cases hdf : DifferentiableAt ℝ f (a * x)
    · exact ((hdf.hasDerivAt.comp x ((hasDerivAt_id x).const_mul a)).deriv).trans (by ring)
    · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ f (a * s)) x := fun h ↦ hdf <| by
        have hlin : DifferentiableAt ℝ (fun y : ℝ ↦ a⁻¹ * y) (a * x) :=
          differentiableAt_id.const_mul a⁻¹
        have hcomp : DifferentiableAt ℝ (fun y ↦ f (a * (a⁻¹ * y))) (a * x) := by
          have h' : DifferentiableAt ℝ (fun s ↦ f (a * s)) (a⁻¹ * (a * x)) := by
            rwa [inv_mul_cancel_left₀ ha]
          exact h'.comp (a * x) hlin
        exact hcomp.congr_of_eventuallyEq (.of_forall fun y ↦ by simp [mul_inv_cancel_left₀ ha])
      rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdf, mul_zero]
  constructor
  · intro hdim ρ θ hθ
    obtain ⟨hdn, hdp, hde, hnt, hpt, het⟩ :=
      hdim (kp⁻¹ * ρ) (ωp⁻¹ * θ)
        (by simpa [Set.mem_preimage, mul_inv_cancel_left₀ hωpos.ne'] using hθ)
    have hrw_ρ : kp * (kp⁻¹ * ρ) = ρ := mul_inv_cancel_left₀ hkpos.ne' ρ
    have hrw_θ : ωp * (ωp⁻¹ * θ) = θ := mul_inv_cancel_left₀ hωpos.ne' θ
    have hlin_ρ : DifferentiableAt ℝ (fun r : ℝ ↦ kp⁻¹ * r) ρ :=
      differentiableAt_id.const_mul kp⁻¹
    have hsc_inv : HasDerivWithinAt (fun t : ℝ ↦ ωp⁻¹ * t) ωp⁻¹ S θ := by
      simpa using (hasDerivWithinAt_id θ S).const_mul ωp⁻¹
    have hmaps_inv : MapsTo (fun t : ℝ ↦ ωp⁻¹ * t) S ((fun t ↦ ωp * t) ⁻¹' S) := fun t ht' ↦ by
      simp [Set.mem_preimage, mul_inv_cancel_left₀ hωpos.ne', ht']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := DifferentiableAt.comp ρ (hdn.const_mul n0⁻¹) hlin_ρ
      exact h1.congr_of_eventuallyEq (.of_forall fun r ↦ by
        simp [hrw_θ, mul_inv_cancel_left₀ hkpos.ne', inv_mul_cancel_left₀ hn0.ne'])
    · have hmc : mMass * cLight ≠ 0 := mul_ne_zero hm.ne' hc.ne'
      have h1 := DifferentiableAt.comp ρ (hdp.const_mul (mMass * cLight)⁻¹) hlin_ρ
      exact h1.congr_of_eventuallyEq (.of_forall fun r ↦ by
        simp only [Function.comp_def, hrw_θ, mul_inv_cancel_left₀ hkpos.ne']
        exact (inv_mul_cancel_left₀ hmc (P (r, θ))).symm)
    · set C := -(mMass * cLight * ωp / eCharge)
      have hC : C ≠ 0 :=
        neg_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero hm.ne' hc.ne') hωpos.ne') he0)
      have h1 := DifferentiableAt.comp ρ (hde.const_mul C⁻¹) hlin_ρ
      exact h1.congr_of_eventuallyEq (.of_forall fun r ↦ by
        dsimp [Function.comp_def]
        rw [hrw_θ, mul_inv_cancel_left₀ hkpos.ne', inv_mul_cancel_left₀ hC])
    · simp only [hv_eq, hrw_ρ] at hnt
      have hpr : partialRho (fun q ↦ n0 * N (kp * q.1, ωp * q.2) *
          (cLight * relVelocity (P (kp * q.1, ωp * q.2)))) (kp⁻¹ * ρ) (ωp⁻¹ * θ) =
          n0 * ωp * partialRho (fun q ↦ N q * relVelocity (P q)) ρ θ := by
        simp only [partialRho_apply, hrw_θ]
        have hfun : (fun s ↦ n0 * N (kp * s, θ) * (cLight * relVelocity (P (kp * s, θ)))) =
            fun s ↦ (n0 * cLight) * (N (kp * s, θ) * relVelocity (P (kp * s, θ))) := by
          ext s; ring
        rw [hfun, deriv_const_mul_field, hscale_deriv (fun r ↦ N (r, θ) * relVelocity (P (r, θ)))
          kp (kp⁻¹ * ρ) hkpos.ne', hrw_ρ]
        linear_combination n0 * deriv (fun r ↦ N (r, θ) * relVelocity (P (r, θ))) ρ * hck
      rw [hpr] at hnt
      have hcomp := (hnt.const_mul n0⁻¹).comp θ hsc_inv hmaps_inv
      have hcomp' : HasDerivWithinAt (fun t ↦ N (ρ, t))
          (n0⁻¹ * -(n0 * ωp * partialRho (fun q ↦ N q * relVelocity (P q)) ρ θ) * ωp⁻¹) S θ := by
        refine hcomp.congr (fun t _ ↦ ?_) ?_ <;>
        · dsimp [Function.comp_def]
          rw [mul_inv_cancel_left₀ hωpos.ne', inv_mul_cancel_left₀ hn0.ne']
      exact hcomp'.congr_deriv (by field_simp [hn0.ne', hωpos.ne'])
    · simp only [hv_eq, hrw_ρ, hrw_θ] at hpt
      have hpr : partialRho (fun q ↦ mMass * cLight * P (kp * q.1, ωp * q.2))
          (kp⁻¹ * ρ) (ωp⁻¹ * θ) = mMass * ωp * partialRho P ρ θ := by
        simp only [partialRho_apply, hrw_θ, deriv_const_mul_field,
          hscale_deriv (fun r ↦ P (r, θ)) kp (kp⁻¹ * ρ) hkpos.ne', hrw_ρ]
        linear_combination mMass * deriv (fun r ↦ P (r, θ)) ρ * hck
      rw [hpr] at hpt
      have hmc : mMass * cLight ≠ 0 := mul_ne_zero hm.ne' hc.ne'
      have hcomp := (hpt.const_mul (mMass * cLight)⁻¹).comp θ hsc_inv hmaps_inv
      have hcomp' : HasDerivWithinAt (fun t ↦ P (ρ, t))
          ((mMass * cLight)⁻¹ *
              (-(cLight * relVelocity (P (ρ, θ))) * (mMass * ωp * partialRho P ρ θ) +
                eCharge * (-(mMass * cLight * ωp / eCharge) * E (ρ, θ)) -
                ωp * ν * (mMass * cLight * P (ρ, θ))) *
            ωp⁻¹) S θ := by
        refine hcomp.congr (fun t _ ↦ ?_) ?_ <;>
        · dsimp [Function.comp_def]
          rw [mul_inv_cancel_left₀ hωpos.ne', inv_mul_cancel_left₀ hmc]
      refine hcomp'.congr_deriv ?_
      field_simp [hm.ne', hc.ne', hωpos.ne', he0]
      ring
    · simp only [hv_eq, hrw_ρ, hrw_θ] at het
      set C := -(mMass * cLight * ωp / eCharge)
      have hC : C ≠ 0 :=
        neg_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero hm.ne' hc.ne') hωpos.ne') he0)
      have hcomp := (het.const_mul C⁻¹).comp θ hsc_inv hmaps_inv
      have hcomp' : HasDerivWithinAt (fun t ↦ E (ρ, t))
          (C⁻¹ * (-4 * Real.pi * eCharge * (n0 * N (ρ, θ)) *
            (cLight * relVelocity (P (ρ, θ)))) * ωp⁻¹) S θ := by
        refine hcomp.congr (fun t _ ↦ ?_) ?_ <;>
        · dsimp [Function.comp_def]
          rw [mul_inv_cancel_left₀ hωpos.ne', inv_mul_cancel_left₀ hC]
      refine hcomp'.congr_deriv ?_
      dsimp [C]
      have h4pi : 4 * Real.pi * eCharge ^ 2 * n0 = mMass * ωp ^ 2 := by
        rw [hωsq]
        field_simp [hm.ne']
      calc
        (-(mMass * cLight * ωp / eCharge))⁻¹ *
              (-4 * Real.pi * eCharge * (n0 * N (ρ, θ)) *
                (cLight * relVelocity (P (ρ, θ)))) * ωp⁻¹
            = (4 * Real.pi * eCharge ^ 2 * n0 / (mMass * ωp ^ 2)) *
                (N (ρ, θ) * relVelocity (P (ρ, θ))) := by
              field_simp [he0, hm.ne', hc.ne', hωpos.ne']
        _ = N (ρ, θ) * relVelocity (P (ρ, θ)) := by
              rw [h4pi, div_self (mul_ne_zero hm.ne' (pow_ne_zero 2 hωpos.ne')), one_mul]
  · intro hnd x t ht
    have hθ : ωp * t ∈ S := ht
    obtain ⟨hdn, hdp, hde, hnt, hpt, het⟩ := hnd (kp * x) (ωp * t) hθ
    have hsc : HasDerivWithinAt (fun τ ↦ ωp * τ) ωp ((fun τ ↦ ωp * τ) ⁻¹' S) t := by
      simpa using (hasDerivWithinAt_id t ((fun τ ↦ ωp * τ) ⁻¹' S)).const_mul ωp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hdn.comp x (differentiableAt_id.const_mul kp)).const_mul n0
    · exact (hdp.comp x (differentiableAt_id.const_mul kp)).const_mul (mMass * cLight)
    · exact (hde.comp x (differentiableAt_id.const_mul kp)).const_mul _
    · simp only [hv_eq]
      have hpr : partialRho (fun q ↦ n0 * N (kp * q.1, ωp * q.2) *
          (cLight * relVelocity (P (kp * q.1, ωp * q.2)))) x t =
          n0 * ωp * partialRho (fun q ↦ N q * relVelocity (P q)) (kp * x) (ωp * t) := by
        simp only [partialRho_apply]
        have hfun : (fun s ↦ n0 * N (kp * s, ωp * t) *
            (cLight * relVelocity (P (kp * s, ωp * t)))) =
            fun s ↦ (n0 * cLight) * (N (kp * s, ωp * t) * relVelocity (P (kp * s, ωp * t))) := by
          ext s; ring
        rw [hfun, deriv_const_mul_field, hscale_deriv
          (fun r ↦ N (r, ωp * t) * relVelocity (P (r, ωp * t))) kp x hkpos.ne']
        linear_combination n0 *
          deriv (fun r ↦ N (r, ωp * t) * relVelocity (P (r, ωp * t))) (kp * x) * hck
      rw [hpr]
      have hcomp := (hnt.comp t hsc (fun _ h ↦ h)).const_mul n0
      exact hcomp.congr_deriv (by ring)
    · simp only [hv_eq]
      have hpr : partialRho (fun q ↦ mMass * cLight * P (kp * q.1, ωp * q.2)) x t =
          mMass * ωp * partialRho P (kp * x) (ωp * t) := by
        simp only [partialRho_apply, deriv_const_mul_field,
          hscale_deriv (fun r ↦ P (r, ωp * t)) kp x hkpos.ne']
        linear_combination mMass * deriv (fun r ↦ P (r, ωp * t)) (kp * x) * hck
      rw [hpr]
      have hcomp := (hpt.comp t hsc (fun _ h ↦ h)).const_mul (mMass * cLight)
      refine hcomp.congr_deriv ?_
      field_simp [he0]
      ring
    · simp only [hv_eq]
      have hcomp := (het.comp t hsc (fun _ h ↦ h)).const_mul (-(mMass * cLight * ωp / eCharge))
      refine hcomp.congr_deriv ?_
      have h4pi : 4 * Real.pi * eCharge ^ 2 * n0 = mMass * ωp ^ 2 := by
        rw [hωsq]
        field_simp [hm.ne']
      calc
        -(mMass * cLight * ωp / eCharge) *
              (N (kp * x, ωp * t) * relVelocity (P (kp * x, ωp * t)) * ωp)
            = -(mMass * ωp ^ 2) * cLight / eCharge *
                (N (kp * x, ωp * t) * relVelocity (P (kp * x, ωp * t))) := by ring
        _ = -4 * Real.pi * eCharge * (n0 * N (kp * x, ωp * t)) *
              (cLight * relVelocity (P (kp * x, ωp * t))) := by
              rw [← h4pi]
              field_simp [he0]

/-- Dimensionless electron density $N(\rho, \theta) = 1 - \partial_\rho E(\rho, \theta)$ determined
by Gauss's law against a uniform unit background of stationary ions. -/
def electronDensity (E : ℝ × ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  1 - partialRho E ρ θ

theorem electronDensity_def (E : ℝ × ℝ → ℝ) :
    electronDensity E = fun ρ θ ↦ 1 - partialRho E ρ θ := by rfl

@[simp, grind =]
theorem electronDensity_apply (E : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    electronDensity E ρ θ = 1 - partialRho E ρ θ := by rfl

/-- Gauss charge-conservation law $\partial_\theta (N + \partial_\rho E) = 0$ for solutions of the
dimensionless cold-plasma system with $C^2$ electric field on an open time domain $U$. -/
theorem gauss_conservation {ν : ℝ} {U : Set ℝ} (hU : IsOpen U) {N P E : ℝ × ℝ → ℝ}
    (hE : ContDiffOn ℝ 2 E (univ ×ˢ U)) (hsol : IsDimensionlessPlasmaSolution ν U N P E)
    (ρ : ℝ) {θ : ℝ} (hθ : θ ∈ U) :
    HasDerivAt (fun t ↦ N (ρ, t) + partialRho E ρ t) 0 θ ∧
      partialTheta (fun q ↦ N q + partialRho E q.1 q.2) ρ θ = 0 := by
  have hΩ : IsOpen (univ ×ˢ U) := (isOpen_univ : IsOpen (univ : Set ℝ)).prod hU
  have hU_mem : U ∈ 𝓝 θ := hU.mem_nhds hθ
  have hN_θ : HasDerivAt (fun t ↦ N (ρ, t))
      (-partialRho (fun q ↦ N q * relVelocity (P q)) ρ θ) θ :=
    (hsol ρ θ hθ).2.2.2.1.hasDerivAt hU_mem
  have hE_θ_eq : ∀ r : ℝ, partialTheta E r θ = N (r, θ) * relVelocity (P (r, θ)) := fun r ↦ by
    rw [partialTheta_apply, ((hsol r θ hθ).2.2.2.2.2.hasDerivAt hU_mem).deriv]
  have hmem : (ρ, θ) ∈ univ ×ˢ U := ⟨trivial, hθ⟩
  have hmixed := (hasDerivAt_partialRho_theta_of_contDiffAt
    (hE.contDiffAt (hΩ.mem_nhds hmem))).1
  have hpr_eq : partialRho (fun q ↦ partialTheta E q.1 q.2) ρ θ =
      partialRho (fun q ↦ N q * relVelocity (P q)) ρ θ := by
    simp only [partialRho_apply]
    congr 1
    ext r
    exact hE_θ_eq r
  rw [hpr_eq] at hmixed
  have hsum : HasDerivAt (fun t ↦ N (ρ, t) + partialRho E ρ t) 0 θ := by
    convert hN_θ.add hmixed using 1
    ring
  exact ⟨hsum, by rw [partialTheta_apply, hsum.deriv]⟩

/-- Gauss reduction on an open time domain $U$: when $E$ is $C^2$, $P$ is $C^1$, and
$N(\rho, \theta) = 1 - \partial_\rho E(\rho, \theta)$, the triple $(N, P, E)$ solves the
dimensionless three-field system if and only if $(P, E)$ solves the reduced two-field hyperbolic
system. -/
theorem isDimensionlessPlasmaSolution_electronDensity_iff {ν : ℝ} {U : Set ℝ} (hU : IsOpen U)
    {P E : ℝ × ℝ → ℝ} (hP : ContDiffOn ℝ 1 P (univ ×ˢ U)) (hE : ContDiffOn ℝ 2 E (univ ×ˢ U)) :
    IsDimensionlessPlasmaSolution ν U (fun q ↦ electronDensity E q.1 q.2) P E ↔
      ∀ (ρ : ℝ), ∀ θ ∈ U,
        HasDerivAt (fun t ↦ P (ρ, t))
          (-relVelocity (P (ρ, θ)) * partialRho P ρ θ - E (ρ, θ) - ν * P (ρ, θ)) θ ∧
        HasDerivAt (fun t ↦ E (ρ, t))
          (-relVelocity (P (ρ, θ)) * partialRho E ρ θ + relVelocity (P (ρ, θ))) θ := by
  have hΩ : IsOpen (univ ×ˢ U) := (isOpen_univ : IsOpen (univ : Set ℝ)).prod hU
  have hE11 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) E (univ ×ˢ U) := hE
  have hprE_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ partialRho E q.1 q.2) (univ ×ˢ U) :=
    contDiffOn_partialRho_of_isOpen hΩ hE11
  constructor
  · intro hsol ρ θ hθ
    have hU_mem : U ∈ 𝓝 θ := hU.mem_nhds hθ
    obtain ⟨-, -, -, -, hPt, hEt⟩ := hsol ρ θ hθ
    refine ⟨hPt.hasDerivAt hU_mem, ?_⟩
    refine (hEt.hasDerivAt hU_mem).congr_deriv ?_
    simp only [electronDensity_apply]
    ring
  · intro hred ρ θ hθ
    have hdN : DifferentiableAt ℝ (fun r ↦ electronDensity E r θ) ρ := by
      have hd := (hasDerivAt_partialRho_of_contDiffOn hprE_c1 le_rfl ρ hθ).differentiableAt
      simpa [electronDensity_apply] using hd.const_sub 1
    have hdP : DifferentiableAt ℝ (fun r ↦ P (r, θ)) ρ :=
      (hasDerivAt_partialRho_of_contDiffOn hP le_rfl ρ hθ).differentiableAt
    have hdE : DifferentiableAt ℝ (fun r ↦ E (r, θ)) ρ :=
      (hasDerivAt_partialRho_of_contDiffOn hE one_le_two ρ hθ).differentiableAt
    have hE_θ_eq : ∀ r : ℝ, partialTheta E r θ =
        electronDensity E r θ * relVelocity (P (r, θ)) := fun r ↦ by
      rw [partialTheta_apply, (hred r θ hθ).2.deriv, electronDensity_apply]
      ring
    have hmem : (ρ, θ) ∈ univ ×ˢ U := ⟨trivial, hθ⟩
    have hmixed := (hasDerivAt_partialRho_theta_of_contDiffAt
      (hE.contDiffAt (hΩ.mem_nhds hmem))).1
    have hNt : HasDerivAt (fun t ↦ electronDensity E ρ t)
        (-partialRho (fun q ↦ electronDensity E q.1 q.2 * relVelocity (P q)) ρ θ) θ := by
      have hpr_eq : partialRho (fun q ↦ partialTheta E q.1 q.2) ρ θ =
          partialRho (fun q ↦ electronDensity E q.1 q.2 * relVelocity (P q)) ρ θ := by
        simp only [partialRho_apply]
        congr 1
        ext r
        exact hE_θ_eq r
      rw [hpr_eq] at hmixed
      simpa [electronDensity_apply] using hmixed.const_sub 1
    refine ⟨hdN, hdP, hdE, hNt.hasDerivWithinAt, (hred ρ θ hθ).1.hasDerivWithinAt, ?_⟩
    refine (hred ρ θ hθ).2.hasDerivWithinAt.congr_deriv ?_
    dsimp only
    rw [electronDensity_apply]
    ring

/-! ### Eulerian Cauchy problem, extended derivative system, and simple waves -/

/-- Classical $C^1$ solution of the reduced relativistic cold collisional plasma Cauchy problem on
$\mathbb{R} \times S$ with initial momentum $P_0$ and electric field $E_0$ at $\theta = 0$. -/
def IsC1PlasmaSolution (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (S : Set ℝ) (P E : ℝ × ℝ → ℝ) : Prop :=
  0 ∈ S ∧
    ContDiffOn ℝ 1 P (univ ×ˢ S) ∧
    ContDiffOn ℝ 1 E (univ ×ˢ S) ∧
    (∀ ρ, P (ρ, 0) = P₀ ρ ∧ E (ρ, 0) = E₀ ρ) ∧
    ∀ ρ, ∀ θ ∈ S,
      HasDerivAt (fun r ↦ P (r, θ)) (partialRho P ρ θ) ρ ∧
      HasDerivAt (fun r ↦ E (r, θ)) (partialRho E ρ θ) ρ ∧
      HasDerivWithinAt (fun t ↦ P (ρ, t))
        (-relVelocity (P (ρ, θ)) * partialRho P ρ θ - E (ρ, θ) - ν * P (ρ, θ)) S θ ∧
      HasDerivWithinAt (fun t ↦ E (ρ, t))
        (-relVelocity (P (ρ, θ)) * partialRho E ρ θ + relVelocity (P (ρ, θ))) S θ

theorem isC1PlasmaSolution_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (S : Set ℝ) (P E : ℝ × ℝ → ℝ) :
    IsC1PlasmaSolution ν P₀ E₀ S P E =
      (0 ∈ S ∧
        ContDiffOn ℝ 1 P (univ ×ˢ S) ∧
        ContDiffOn ℝ 1 E (univ ×ˢ S) ∧
        (∀ ρ, P (ρ, 0) = P₀ ρ ∧ E (ρ, 0) = E₀ ρ) ∧
        ∀ ρ, ∀ θ ∈ S,
          HasDerivAt (fun r ↦ P (r, θ)) (partialRho P ρ θ) ρ ∧
          HasDerivAt (fun r ↦ E (r, θ)) (partialRho E ρ θ) ρ ∧
          HasDerivWithinAt (fun t ↦ P (ρ, t))
            (-relVelocity (P (ρ, θ)) * partialRho P ρ θ - E (ρ, θ) - ν * P (ρ, θ)) S θ ∧
          HasDerivWithinAt (fun t ↦ E (ρ, t))
            (-relVelocity (P (ρ, θ)) * partialRho E ρ θ + relVelocity (P (ρ, θ))) S θ) := by rfl

@[grind =]
theorem isC1PlasmaSolution_iff (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (S : Set ℝ) (P E : ℝ × ℝ → ℝ) :
    IsC1PlasmaSolution ν P₀ E₀ S P E ↔
      0 ∈ S ∧
        ContDiffOn ℝ 1 P (univ ×ˢ S) ∧
        ContDiffOn ℝ 1 E (univ ×ˢ S) ∧
        (∀ ρ, P (ρ, 0) = P₀ ρ ∧ E (ρ, 0) = E₀ ρ) ∧
        ∀ ρ, ∀ θ ∈ S,
          HasDerivAt (fun r ↦ P (r, θ)) (partialRho P ρ θ) ρ ∧
          HasDerivAt (fun r ↦ E (r, θ)) (partialRho E ρ θ) ρ ∧
          HasDerivWithinAt (fun t ↦ P (ρ, t))
            (-relVelocity (P (ρ, θ)) * partialRho P ρ θ - E (ρ, θ) - ν * P (ρ, θ)) S θ ∧
          HasDerivWithinAt (fun t ↦ E (ρ, t))
            (-relVelocity (P (ρ, θ)) * partialRho E ρ θ + relVelocity (P (ρ, θ))) S θ := by rfl

/-- Restriction of a $C^1$ plasma solution to a smaller time domain $S_1 \subseteq S_2$ containing
$0$. -/
theorem IsC1PlasmaSolution.mono {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {S₁ S₂ : Set ℝ} {P E : ℝ × ℝ → ℝ}
    (h : IsC1PlasmaSolution ν P₀ E₀ S₂ P E) (h0 : 0 ∈ S₁) (hsub : S₁ ⊆ S₂) :
    IsC1PlasmaSolution ν P₀ E₀ S₁ P E := by
  obtain ⟨-, hP, hE, hinit, hder⟩ := h
  refine ⟨h0, hP.mono (prod_mono_right hsub), hE.mono (prod_mono_right hsub), hinit,
    fun ρ θ hθ ↦ ?_⟩
  obtain ⟨hPr, hEr, hPt, hEt⟩ := hder ρ θ (hsub hθ)
  exact ⟨hPr, hEr, hPt.mono hsub, hEt.mono hsub⟩

/-- Classical $C^2$ solution of the reduced relativistic cold collisional plasma Cauchy problem on
$\mathbb{R} \times S$. -/
def IsClassicalPlasmaSolution (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (S : Set ℝ) (P E : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 P (univ ×ˢ S) ∧
    ContDiffOn ℝ 2 E (univ ×ˢ S) ∧
    IsC1PlasmaSolution ν P₀ E₀ S P E

theorem isClassicalPlasmaSolution_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (S : Set ℝ)
    (P E : ℝ × ℝ → ℝ) :
    IsClassicalPlasmaSolution ν P₀ E₀ S P E =
      (ContDiffOn ℝ 2 P (univ ×ˢ S) ∧
        ContDiffOn ℝ 2 E (univ ×ˢ S) ∧
        IsC1PlasmaSolution ν P₀ E₀ S P E) := by rfl

@[grind =]
theorem isClassicalPlasmaSolution_iff (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (S : Set ℝ)
    (P E : ℝ × ℝ → ℝ) :
    IsClassicalPlasmaSolution ν P₀ E₀ S P E ↔
      ContDiffOn ℝ 2 P (univ ×ˢ S) ∧
        ContDiffOn ℝ 2 E (univ ×ˢ S) ∧
        IsC1PlasmaSolution ν P₀ E₀ S P E := by rfl

/-- Every classical $C^2$ plasma solution is in particular a $C^1$ plasma solution. -/
theorem IsClassicalPlasmaSolution.isC1PlasmaSolution {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {S : Set ℝ}
    {P E : ℝ × ℝ → ℝ} (h : IsClassicalPlasmaSolution ν P₀ E₀ S P E) :
    IsC1PlasmaSolution ν P₀ E₀ S P E :=
  h.2.2

/-- Restriction of a classical $C^2$ plasma solution to a smaller time domain $S_1 \subseteq S_2$
containing $0$. -/
theorem IsClassicalPlasmaSolution.mono {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    {P E : ℝ × ℝ → ℝ} (h : IsClassicalPlasmaSolution ν P₀ E₀ S₂ P E) (h0 : 0 ∈ S₁)
    (hsub : S₁ ⊆ S₂) : IsClassicalPlasmaSolution ν P₀ E₀ S₁ P E :=
  ⟨h.1.mono (prod_mono_right hsub), h.2.1.mono (prod_mono_right hsub),
    h.2.2.mono h0 hsub⟩

/-- Extended Eulerian Cauchy problem for the spatial derivative fields $Q = \partial_\rho P$ and
$D = \partial_\rho E$ coupled to momentum $P$ on $\mathbb{R} \times S$. -/
def IsExtendedDerivativeSolution (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (S : Set ℝ)
    (P Q D : ℝ × ℝ → ℝ) : Prop :=
  0 ∈ S ∧
    ContDiffOn ℝ 1 Q (univ ×ˢ S) ∧
    ContDiffOn ℝ 1 D (univ ×ˢ S) ∧
    (∀ ρ, Q (ρ, 0) = deriv P₀ ρ ∧ D (ρ, 0) = deriv E₀ ρ) ∧
    ∀ ρ, ∀ θ ∈ S,
      HasDerivAt (fun r ↦ Q (r, θ)) (partialRho Q ρ θ) ρ ∧
      HasDerivAt (fun r ↦ D (r, θ)) (partialRho D ρ θ) ρ ∧
      HasDerivWithinAt (fun t ↦ Q (ρ, t))
        (-relVelocity (P (ρ, θ)) * partialRho Q ρ θ - D (ρ, θ) -
          relCurvature (P (ρ, θ)) * Q (ρ, θ) ^ 2 - ν * Q (ρ, θ)) S θ ∧
      HasDerivWithinAt (fun t ↦ D (ρ, t))
        (-relVelocity (P (ρ, θ)) * partialRho D ρ θ +
          (1 - D (ρ, θ)) * relCurvature (P (ρ, θ)) * Q (ρ, θ)) S θ

theorem isExtendedDerivativeSolution_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (S : Set ℝ)
    (P Q D : ℝ × ℝ → ℝ) :
    IsExtendedDerivativeSolution ν P₀ E₀ S P Q D =
      (0 ∈ S ∧
        ContDiffOn ℝ 1 Q (univ ×ˢ S) ∧
        ContDiffOn ℝ 1 D (univ ×ˢ S) ∧
        (∀ ρ, Q (ρ, 0) = deriv P₀ ρ ∧ D (ρ, 0) = deriv E₀ ρ) ∧
        ∀ ρ, ∀ θ ∈ S,
          HasDerivAt (fun r ↦ Q (r, θ)) (partialRho Q ρ θ) ρ ∧
          HasDerivAt (fun r ↦ D (r, θ)) (partialRho D ρ θ) ρ ∧
          HasDerivWithinAt (fun t ↦ Q (ρ, t))
            (-relVelocity (P (ρ, θ)) * partialRho Q ρ θ - D (ρ, θ) -
              relCurvature (P (ρ, θ)) * Q (ρ, θ) ^ 2 - ν * Q (ρ, θ)) S θ ∧
          HasDerivWithinAt (fun t ↦ D (ρ, t))
            (-relVelocity (P (ρ, θ)) * partialRho D ρ θ +
              (1 - D (ρ, θ)) * relCurvature (P (ρ, θ)) * Q (ρ, θ)) S θ) := by rfl

@[grind =]
theorem isExtendedDerivativeSolution_iff (ν : ℝ) (P₀ E₀ : ℝ → ℝ) (S : Set ℝ)
    (P Q D : ℝ × ℝ → ℝ) :
    IsExtendedDerivativeSolution ν P₀ E₀ S P Q D ↔
      0 ∈ S ∧
        ContDiffOn ℝ 1 Q (univ ×ˢ S) ∧
        ContDiffOn ℝ 1 D (univ ×ˢ S) ∧
        (∀ ρ, Q (ρ, 0) = deriv P₀ ρ ∧ D (ρ, 0) = deriv E₀ ρ) ∧
        ∀ ρ, ∀ θ ∈ S,
          HasDerivAt (fun r ↦ Q (r, θ)) (partialRho Q ρ θ) ρ ∧
          HasDerivAt (fun r ↦ D (r, θ)) (partialRho D ρ θ) ρ ∧
          HasDerivWithinAt (fun t ↦ Q (ρ, t))
            (-relVelocity (P (ρ, θ)) * partialRho Q ρ θ - D (ρ, θ) -
              relCurvature (P (ρ, θ)) * Q (ρ, θ) ^ 2 - ν * Q (ρ, θ)) S θ ∧
          HasDerivWithinAt (fun t ↦ D (ρ, t))
            (-relVelocity (P (ρ, θ)) * partialRho D ρ θ +
              (1 - D (ρ, θ)) * relCurvature (P (ρ, θ)) * Q (ρ, θ)) S θ := by rfl

/-- Restriction of an extended spatial-derivative solution to $S_1 \subseteq S_2$ with $0 \in S_1$.
-/
theorem IsExtendedDerivativeSolution.mono {ν : ℝ} {P₀ E₀ : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    {P Q D : ℝ × ℝ → ℝ} (h : IsExtendedDerivativeSolution ν P₀ E₀ S₂ P Q D) (h0 : 0 ∈ S₁)
    (hsub : S₁ ⊆ S₂) : IsExtendedDerivativeSolution ν P₀ E₀ S₁ P Q D := by
  obtain ⟨-, hQ, hD, hinit, hder⟩ := h
  refine ⟨h0, hQ.mono (prod_mono_right hsub), hD.mono (prod_mono_right hsub), hinit,
    fun ρ θ hθ ↦ ?_⟩
  obtain ⟨hQr, hDr, hQt, hDt⟩ := hder ρ θ (hsub hθ)
  exact ⟨hQr, hDr, hQt.mono hsub, hDt.mono hsub⟩

/-- If $(P, E)$ is a classical $C^2$ solution on an open time neighborhood $U$ of $0$, then for any
subset $S \subseteq U$ containing $0$, the spatial derivatives $Q = \partial_\rho P$ and
$D = \partial_\rho E$ solve the extended derivative system on $S$. -/
theorem IsClassicalPlasmaSolution.isExtendedDerivativeSolution {ν : ℝ} {P₀ E₀ : ℝ → ℝ}
    {U S : Set ℝ} {P E : ℝ × ℝ → ℝ} (h : IsClassicalPlasmaSolution ν P₀ E₀ U P E)
    (hU : IsOpen U) (h0 : 0 ∈ S) (hsub : S ⊆ U) :
    IsExtendedDerivativeSolution ν P₀ E₀ S P
      (fun q ↦ partialRho P q.1 q.2) (fun q ↦ partialRho E q.1 q.2) := by
  refine IsExtendedDerivativeSolution.mono ?_ h0 hsub
  obtain ⟨hP2, hE2, h0U, -, -, hinit, hder⟩ := h
  have hΩ : IsOpen (univ ×ˢ U) := (isOpen_univ : IsOpen (univ : Set ℝ)).prod hU
  let Q : ℝ × ℝ → ℝ := fun q ↦ partialRho P q.1 q.2
  let D : ℝ × ℝ → ℝ := fun q ↦ partialRho E q.1 q.2
  have hP11 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) P (univ ×ˢ U) := hP2
  have hE11 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) E (univ ×ˢ U) := hE2
  have hQ1 : ContDiffOn ℝ 1 Q (univ ×ˢ U) := contDiffOn_partialRho_of_isOpen hΩ hP11
  have hD1 : ContDiffOn ℝ 1 D (univ ×ˢ U) := contDiffOn_partialRho_of_isOpen hΩ hE11
  refine ⟨h0U, hQ1, hD1, ?_, fun ρ θ hθ ↦ ?_⟩
  · intro ρ
    have hP0 : (fun r ↦ P (r, 0)) = P₀ := funext fun r ↦ (hinit r).1
    have hE0 : (fun r ↦ E (r, 0)) = E₀ := funext fun r ↦ (hinit r).2
    exact ⟨by simp [partialRho_apply, hP0], by simp [partialRho_apply, hE0]⟩
  · have hU_mem : U ∈ 𝓝 θ := hU.mem_nhds hθ
    have hQr : HasDerivAt (fun r ↦ Q (r, θ)) (partialRho Q ρ θ) ρ :=
      hasDerivAt_partialRho_of_contDiffOn hQ1 le_rfl ρ hθ
    have hDr : HasDerivAt (fun r ↦ D (r, θ)) (partialRho D ρ θ) ρ :=
      hasDerivAt_partialRho_of_contDiffOn hD1 le_rfl ρ hθ
    have hPr : HasDerivAt (fun r ↦ P (r, θ)) (Q (ρ, θ)) ρ := (hder ρ θ hθ).1
    have hEr : HasDerivAt (fun r ↦ E (r, θ)) (D (ρ, θ)) ρ := (hder ρ θ hθ).2.1
    have hVr : HasDerivAt (fun r ↦ relVelocity (P (r, θ)))
        (relCurvature (P (ρ, θ)) * Q (ρ, θ)) ρ := by
      simpa [Function.comp_def] using (hasDerivAt_relVelocity (P (ρ, θ))).comp ρ hPr
    have hPt_eq : ∀ r, partialTheta P r θ =
        -relVelocity (P (r, θ)) * Q (r, θ) - E (r, θ) - ν * P (r, θ) := fun r ↦ by
      rw [partialTheta_apply, ((hder r θ hθ).2.2.1.hasDerivAt hU_mem).deriv]
    have hEt_eq : ∀ r, partialTheta E r θ =
        -relVelocity (P (r, θ)) * D (r, θ) + relVelocity (P (r, θ)) := fun r ↦ by
      rw [partialTheta_apply, ((hder r θ hθ).2.2.2.hasDerivAt hU_mem).deriv]
    have hP_rhs : HasDerivAt (fun r ↦ partialTheta P r θ)
        (-relVelocity (P (ρ, θ)) * partialRho Q ρ θ - D (ρ, θ) -
          relCurvature (P (ρ, θ)) * Q (ρ, θ) ^ 2 - ν * Q (ρ, θ)) ρ := by
      have h1 := ((hVr.neg.mul hQr).sub hEr).sub (hPr.const_mul ν)
      have h1' : HasDerivAt (fun r ↦ partialTheta P r θ)
          (-(relCurvature (P (ρ, θ)) * Q (ρ, θ)) * Q (ρ, θ) +
            (-relVelocity (P (ρ, θ))) * partialRho Q ρ θ - D (ρ, θ) - ν * Q (ρ, θ)) ρ :=
        h1.congr_of_eventuallyEq (.of_forall fun r ↦ hPt_eq r)
      exact h1'.congr_deriv (by ring)
    have hE_rhs : HasDerivAt (fun r ↦ partialTheta E r θ)
        (-relVelocity (P (ρ, θ)) * partialRho D ρ θ +
          (1 - D (ρ, θ)) * relCurvature (P (ρ, θ)) * Q (ρ, θ)) ρ := by
      have h1 := (hVr.neg.mul hDr).add hVr
      have h1' : HasDerivAt (fun r ↦ partialTheta E r θ)
          (-(relCurvature (P (ρ, θ)) * Q (ρ, θ)) * D (ρ, θ) +
            (-relVelocity (P (ρ, θ))) * partialRho D ρ θ +
            relCurvature (P (ρ, θ)) * Q (ρ, θ)) ρ :=
        h1.congr_of_eventuallyEq (.of_forall fun r ↦ hEt_eq r)
      exact h1'.congr_deriv (by ring)
    have hmem : (ρ, θ) ∈ univ ×ˢ U := ⟨trivial, hθ⟩
    have hQt := (hasDerivAt_partialRho_theta_of_contDiffAt
      (hP2.contDiffAt (hΩ.mem_nhds hmem))).1
    have hDt := (hasDerivAt_partialRho_theta_of_contDiffAt
      (hE2.contDiffAt (hΩ.mem_nhds hmem))).1
    rw [partialRho_apply, hP_rhs.deriv] at hQt
    rw [partialRho_apply, hE_rhs.deriv] at hDt
    exact ⟨hQr, hDr, hQt.hasDerivWithinAt, hDt.hasDerivWithinAt⟩

/-- Simple-wave profile $w : \mathbb{R} \to \mathbb{R}$ on $U \subseteq \mathbb{R}$ satisfying the
cleared-denominator simple-wave ODE $(w(P) + \nu P) w'(P) = -V(P)$. -/
def IsSimpleWaveProfile (ν : ℝ) (w : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∀ p ∈ U, DifferentiableAt ℝ w p ∧ (w p + ν * p) * deriv w p = -relVelocity p

theorem isSimpleWaveProfile_def (ν : ℝ) (w : ℝ → ℝ) (U : Set ℝ) :
    IsSimpleWaveProfile ν w U =
      (∀ p ∈ U, DifferentiableAt ℝ w p ∧ (w p + ν * p) * deriv w p = -relVelocity p) := by rfl

@[grind =]
theorem isSimpleWaveProfile_iff (ν : ℝ) (w : ℝ → ℝ) (U : Set ℝ) :
    IsSimpleWaveProfile ν w U ↔
      ∀ p ∈ U, DifferentiableAt ℝ w p ∧ (w p + ν * p) * deriv w p = -relVelocity p := by rfl

/-- Away from points where $w(p) + \nu p = 0$, a simple-wave profile satisfies the quotient ODE
$w'(p) = -V(p) / (w(p) + \nu p)$. -/
theorem IsSimpleWaveProfile.deriv_eq_of_add_mul_ne_zero {ν : ℝ} {w : ℝ → ℝ} {U : Set ℝ}
    (hw : IsSimpleWaveProfile ν w U) {p : ℝ} (hp : p ∈ U) (hne : w p + ν * p ≠ 0) :
    deriv w p = -relVelocity p / (w p + ν * p) :=
  eq_div_of_mul_eq hne (by rw [mul_comm]; exact (hw p hp).2)

/-- Cauchy initial data $(P_0, E_0)$ generated by a differentiable simple-wave relation
$E_0(\rho) = w(P_0(\rho))$ satisfying $(w(P_0(\rho)) + \nu P_0(\rho)) w'(P_0(\rho)) = -V(P_0(\rho))$
for all $\rho \in \mathbb{R}$. -/
def IsSimpleWaveData (ν : ℝ) (P₀ E₀ : ℝ → ℝ) : Prop :=
  ∃ w : ℝ → ℝ, Differentiable ℝ w ∧ (∀ ρ, E₀ ρ = w (P₀ ρ)) ∧
    ∀ ρ, (w (P₀ ρ) + ν * P₀ ρ) * deriv w (P₀ ρ) = -relVelocity (P₀ ρ)

theorem isSimpleWaveData_def (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    IsSimpleWaveData ν P₀ E₀ =
      (∃ w : ℝ → ℝ, Differentiable ℝ w ∧ (∀ ρ, E₀ ρ = w (P₀ ρ)) ∧
        ∀ ρ, (w (P₀ ρ) + ν * P₀ ρ) * deriv w (P₀ ρ) = -relVelocity (P₀ ρ)) := by rfl

@[grind =]
theorem isSimpleWaveData_iff (ν : ℝ) (P₀ E₀ : ℝ → ℝ) :
    IsSimpleWaveData ν P₀ E₀ ↔
      ∃ w : ℝ → ℝ, Differentiable ℝ w ∧ (∀ ρ, E₀ ρ = w (P₀ ρ)) ∧
        ∀ ρ, (w (P₀ ρ) + ν * P₀ ρ) * deriv w (P₀ ρ) = -relVelocity (P₀ ρ) := by rfl

/-- In the collisionless case $\nu = 0$, differentiable simple-wave initial data $(P_0, E_0)$ have
spatially constant characteristic energy $2\sqrt{1 + P_0(\rho)^2} + E_0(\rho)^2$ on $\mathbb{R}$. -/
theorem charEnergy_eq_of_isSimpleWaveData_zero {P₀ E₀ : ℝ → ℝ} (hP₀ : Differentiable ℝ P₀)
    (hsw : IsSimpleWaveData 0 P₀ E₀) (ρ₁ ρ₂ : ℝ) :
    charEnergy (P₀ ρ₁) (E₀ ρ₁) = charEnergy (P₀ ρ₂) (E₀ ρ₂) := by
  obtain ⟨w, hw, hE₀, hrel⟩ := hsw
  let f : ℝ → ℝ := fun ρ ↦ charEnergy (P₀ ρ) (E₀ ρ)
  have hdf : ∀ ρ, HasDerivAt f 0 ρ := fun ρ ↦ by
    have hP : HasDerivAt P₀ (deriv P₀ ρ) ρ := (hP₀ ρ).hasDerivAt
    have hwP : HasDerivAt w (deriv w (P₀ ρ)) (P₀ ρ) := (hw (P₀ ρ)).hasDerivAt
    have hE : HasDerivAt E₀ (deriv w (P₀ ρ) * deriv P₀ ρ) ρ :=
      (hwP.comp ρ hP).congr_of_eventuallyEq (.of_forall fun r ↦ hE₀ r)
    have hg : HasDerivAt (fun r ↦ lorentzGamma (P₀ r)) (relVelocity (P₀ ρ) * deriv P₀ ρ) ρ :=
      (hasDerivAt_lorentzGamma (P₀ ρ)).comp ρ hP
    have htot : HasDerivAt f
        (2 * (relVelocity (P₀ ρ) * deriv P₀ ρ) +
          (2 : ℕ) * E₀ ρ ^ (2 - 1) * (deriv w (P₀ ρ) * deriv P₀ ρ)) ρ := by
      have hfun : f = fun r ↦ 2 * lorentzGamma (P₀ r) + E₀ r ^ 2 :=
        funext fun r ↦ by simp [f, charEnergy_apply, lorentzGamma_apply]
      rw [hfun]
      exact (hg.const_mul 2).add (hE.pow 2)
    refine htot.congr_deriv ?_
    have hr := hrel ρ
    simp only [zero_mul, add_zero] at hr
    rw [hE₀ ρ]
    linear_combination 2 * deriv P₀ ρ * hr
  have hdiff : Differentiable ℝ f := fun ρ ↦ (hdf ρ).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun ρ ↦ (hdf ρ).deriv) ρ₁ ρ₂

end Papers.arxiv_2103_11685

end

end
