module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Sickotra, "Solitons: Kinks,
   Collisions and Breathers", arXiv:2103.12916 (v1), https://arxiv.org/abs/2103.12916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core Definitions for Nonlinear Klein–Gordon, Sine–Gordon, and φ⁴ Solitons

This module defines the fundamental potentials, vacuum conditions, classical PDE solution
predicates, kink/antikink boundary specifications, energy and momentum functionals, topological
charge, and Lorentz boost transformations for *Solitons: Kinks, Collisions and Breathers*
(`arXiv:2103.12916v1`).

## Main declarations

* `Papers.arxiv_2103_12916.sgPotential`, `Papers.arxiv_2103_12916.phi4Potential`: the
  Sine–Gordon potential `V(u) = 1 - cos u` and the `φ⁴` potential `V(u) = (1 - u²)² / 2`.
* `Papers.arxiv_2103_12916.IsVacuum`, `Papers.arxiv_2103_12916.AreNeighbouringVacua`:
  vacuum zeros and neighbouring vacuum pairs.
* `Papers.arxiv_2103_12916.IsKleinGordonSolOn`, `Papers.arxiv_2103_12916.IsKleinGordonSol`,
  `Papers.arxiv_2103_12916.IsSineGordonSolOn`, `Papers.arxiv_2103_12916.IsSineGordonSol`,
  `Papers.arxiv_2103_12916.IsPhi4SolOn`, `Papers.arxiv_2103_12916.IsPhi4Sol`, and
  `Papers.arxiv_2103_12916.IsLinearizedSGSol`: classical PDE predicates.
* `Papers.arxiv_2103_12916.IsKinkBoundary`, `Papers.arxiv_2103_12916.IsAntikinkBoundary`,
  `Papers.arxiv_2103_12916.IsKink`, `Papers.arxiv_2103_12916.IsAntikink`,
  `Papers.arxiv_2103_12916.reflectX`: asymptotic kink/antikink conditions and reflection.
* `Papers.arxiv_2103_12916.energyDensity`, `Papers.arxiv_2103_12916.totalEnergy`,
  `Papers.arxiv_2103_12916.momentumDensity`, `Papers.arxiv_2103_12916.totalMomentum`,
  `Papers.arxiv_2103_12916.topologicalCharge`: field-theoretic observables.
* `Papers.arxiv_2103_12916.lorentzGamma`, `Papers.arxiv_2103_12916.lorentzBoostField`:
  Lorentz factor `γ = (1 - v²)⁻¹/²` and relativistic field boost.

## Source correspondence

* `solitons_project_sickotra_arXiv.tex`, Section 2 (`\label{s:kgequ}`): Klein–Gordon PDE
  \eqref{kgequ} and vacuum definition.
* Section 3 (`\label{s:s:sG}`, `\label{s:linsg}`): Sine–Gordon potential, PDE \eqref{sGequ},
  and linearised SG equation.
* Section 4.1–4.2 (`\label{s:consvlaw}`): kink/antikink boundary conditions
  \eqref{kinkbound}–\eqref{akinkbound}, energy \eqref{energy}, momentum \eqref{mom}, and energy
  density \eqref{engden}.
* Section 4.5 (`\label{s:s: lorentz}`): Lorentz factor \eqref{gamma} and transform \eqref{lortrans}.
* Section 5.1.1 (`\label{s:s:kk}`): topological charge \eqref{topcharge}.

## Formalization notes

* Section 4.1.2 (line 284) prints `V(u_*) = -2u(1 - u²) = 0` (which is `V'(u_*) = 0`, having
  additional root `u = 0`) when finding the vacua `u = ±1` of `V(u) = (1 - u²)² / 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter MeasureTheory Set
open scoped Topology

/-! ### Potentials and Vacua -/

section Potentials

/-- The Sine–Gordon potential `V(u) = 1 - cos u`. -/
def sgPotential (u : ℝ) : ℝ :=
  1 - Real.cos u

theorem sgPotential_def (u : ℝ) : sgPotential u = 1 - Real.cos u := (rfl)

@[simp]
theorem sgPotential_apply (u : ℝ) : sgPotential u = 1 - Real.cos u := (rfl)

/-- The Sine–Gordon potential is everywhere nonnegative. -/
theorem sgPotential_nonneg (u : ℝ) : 0 ≤ sgPotential u := by
  rw [sgPotential_apply]
  linarith [Real.cos_le_one u]

/-- The Sine–Gordon potential is smooth of every order. -/
theorem contDiff_sgPotential {n : WithTop ℕ∞} : ContDiff ℝ n sgPotential := by
  have h : sgPotential = fun u : ℝ ↦ 1 - Real.cos u := (rfl)
  rw [h]
  exact contDiff_const.sub Real.contDiff_cos

/-- Derivative of the Sine–Gordon potential: `V'(u) = sin u`. -/
theorem hasDerivAt_sgPotential (u : ℝ) : HasDerivAt sgPotential (Real.sin u) u := by
  have h : sgPotential = fun y : ℝ ↦ 1 - Real.cos y := funext sgPotential_def
  rw [h]
  have hsub := (hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)
  convert hsub using 1
  simp only [zero_sub, neg_neg]

@[simp]
theorem deriv_sgPotential (u : ℝ) : deriv sgPotential u = Real.sin u :=
  (hasDerivAt_sgPotential u).deriv

/-- The zeros (vacua) of the Sine–Gordon potential are precisely `2πn` for `n ∈ ℤ`. -/
theorem sgPotential_eq_zero_iff {u : ℝ} :
    sgPotential u = 0 ↔ ∃ n : ℤ, u = 2 * Real.pi * n := by
  rw [sgPotential_apply, sub_eq_zero, eq_comm, Real.cos_eq_one_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-- The `φ⁴` double-well potential `V(u) = (1 - u²)² / 2`. -/
def phi4Potential (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - u ^ 2) ^ 2

theorem phi4Potential_def (u : ℝ) : phi4Potential u = (1 / 2 : ℝ) * (1 - u ^ 2) ^ 2 := (rfl)

@[simp]
theorem phi4Potential_apply (u : ℝ) : phi4Potential u = (1 / 2 : ℝ) * (1 - u ^ 2) ^ 2 := (rfl)

/-- The `φ⁴` potential is everywhere nonnegative. -/
theorem phi4Potential_nonneg (u : ℝ) : 0 ≤ phi4Potential u := by
  rw [phi4Potential_apply]
  positivity

/-- The `φ⁴` potential is smooth of every order. -/
theorem contDiff_phi4Potential {n : WithTop ℕ∞} : ContDiff ℝ n phi4Potential := by
  have h : phi4Potential = fun u : ℝ ↦ (1 / 2 : ℝ) * (1 - u ^ 2) ^ 2 := funext phi4Potential_def
  rw [h]
  fun_prop

/-- Derivative of the `φ⁴` potential: `V'(u) = -2 u (1 - u²)`. -/
theorem hasDerivAt_phi4Potential (u : ℝ) :
    HasDerivAt phi4Potential (-2 * u * (1 - u ^ 2)) u := by
  have h : phi4Potential = fun y : ℝ ↦ (1 / 2 : ℝ) * (1 - y ^ 2) ^ 2 := funext phi4Potential_def
  rw [h]
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * u) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u) using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ 2) (2 * (1 - u ^ 2) * (-2 * u)) u := by
    convert h1.pow 2 using 1
    ring
  convert h2.const_mul (1 / 2 : ℝ) using 1
  ring

@[simp]
theorem deriv_phi4Potential (u : ℝ) :
    deriv phi4Potential u = -2 * u * (1 - u ^ 2) :=
  (hasDerivAt_phi4Potential u).deriv

/-- The vacua of the `φ⁴` potential are precisely `u = -1` and `u = 1`. -/
theorem phi4Potential_eq_zero_iff {u : ℝ} :
    phi4Potential u = 0 ↔ u = -1 ∨ u = 1 := by
  rw [phi4Potential_apply]
  constructor
  · intro h
    have hsq : (1 - u ^ 2) ^ 2 = 0 := by linarith
    have h1 : 1 - u ^ 2 = 0 := sq_eq_zero_iff.mp hsq
    have h2 : (1 - u) * (1 + u) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h1u | h1pu
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- A value `u₀ ∈ ℝ` is a vacuum of potential `V` when `V u₀ = 0`. -/
def IsVacuum (V : ℝ → ℝ) (u₀ : ℝ) : Prop :=
  V u₀ = 0

theorem isVacuum_def (V : ℝ → ℝ) (u₀ : ℝ) : IsVacuum V u₀ = (V u₀ = 0) := (rfl)

@[simp]
theorem isVacuum_iff (V : ℝ → ℝ) (u₀ : ℝ) : IsVacuum V u₀ ↔ V u₀ = 0 := (Iff.rfl)

/-- Two values `u₀ < u₁` are neighbouring vacua of `V` if both are vacua and `V` has no zeros
in `(u₀, u₁)`. -/
def AreNeighbouringVacua (V : ℝ → ℝ) (u₀ u₁ : ℝ) : Prop :=
  u₀ < u₁ ∧ IsVacuum V u₀ ∧ IsVacuum V u₁ ∧ ∀ w ∈ Set.Ioo u₀ u₁, V w ≠ 0

theorem areNeighbouringVacua_def (V : ℝ → ℝ) (u₀ u₁ : ℝ) :
    AreNeighbouringVacua V u₀ u₁ =
      (u₀ < u₁ ∧ IsVacuum V u₀ ∧ IsVacuum V u₁ ∧ ∀ w ∈ Set.Ioo u₀ u₁, V w ≠ 0) := (rfl)

@[simp]
theorem areNeighbouringVacua_iff (V : ℝ → ℝ) (u₀ u₁ : ℝ) :
    AreNeighbouringVacua V u₀ u₁ ↔
      u₀ < u₁ ∧ IsVacuum V u₀ ∧ IsVacuum V u₁ ∧ ∀ w ∈ Set.Ioo u₀ u₁, V w ≠ 0 := (Iff.rfl)

/-- `0` and `2π` are neighbouring vacua of the Sine–Gordon potential. -/
theorem areNeighbouringVacua_sgPotential :
    AreNeighbouringVacua sgPotential 0 (2 * Real.pi) := by
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro w hw hzero
    rw [sgPotential_eq_zero_iff] at hzero
    rcases hzero with ⟨n, rfl⟩
    have h0 : (0 : ℝ) < n := by
      by_contra hle
      push Not at hle
      have : 2 * Real.pi * (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast hle)
      linarith [hw.1]
    have h1 : (n : ℝ) < 1 := by
      by_contra hge
      push Not at hge
      have : 2 * Real.pi ≤ 2 * Real.pi * (n : ℝ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast hge)
      linarith [hw.2]
    have hn1 : (0 : ℤ) < n := by exact_mod_cast h0
    have hn2 : n < 1 := by exact_mod_cast h1
    omega

/-- `-1` and `1` are neighbouring vacua of the `φ⁴` potential. -/
theorem areNeighbouringVacua_phi4Potential :
    AreNeighbouringVacua phi4Potential (-1) 1 := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro w hw hzero
    rw [phi4Potential_eq_zero_iff] at hzero
    rcases hzero with rfl | rfl <;> linarith [hw.1, hw.2]

end Potentials

/-! ### Classical PDE Solution Predicates -/

section PDEPredicates

/-- Classical solution of the `(1+1)`-dimensional nonlinear Klein–Gordon equation
`u_tt - u_xx + V'(u) = 0` on a space-time set `Ω ⊆ ℝ × ℝ`. Space `x` is the first argument and
time `t` is the second argument, matching `u(x, t)`. -/
def IsKleinGordonSolOn (V : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
    DifferentiableAt ℝ V (u x t) ∧
    deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + deriv V (u x t) = 0

theorem isKleinGordonSolOn_def (V : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) :
    IsKleinGordonSolOn V Ω u =
      ∀ x t, (x, t) ∈ Ω →
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
        DifferentiableAt ℝ V (u x t) ∧
        deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
          deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + deriv V (u x t) = 0 := (rfl)

@[simp]
theorem isKleinGordonSolOn_iff (V : ℝ → ℝ) (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) :
    IsKleinGordonSolOn V Ω u ↔
      ∀ x t, (x, t) ∈ Ω →
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
        DifferentiableAt ℝ V (u x t) ∧
        deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
          deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + deriv V (u x t) = 0 := (Iff.rfl)

/-- Global classical solution of `u_tt - u_xx + V'(u) = 0` on all of `ℝ × ℝ`. -/
def IsKleinGordonSol (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsKleinGordonSolOn V Set.univ u

theorem isKleinGordonSol_def (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsKleinGordonSol V u = IsKleinGordonSolOn V Set.univ u := (rfl)

@[simp]
theorem isKleinGordonSol_iff (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsKleinGordonSol V u ↔
      ∀ x t,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
        DifferentiableAt ℝ V (u x t) ∧
        deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
          deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + deriv V (u x t) = 0 := by
  simp [IsKleinGordonSol]

/-- Classical solution of the Sine–Gordon equation `u_tt - u_xx + sin u = 0` on `Ω`. -/
def IsSineGordonSolOn (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) : Prop :=
  IsKleinGordonSolOn sgPotential Ω u

theorem isSineGordonSolOn_def (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) :
    IsSineGordonSolOn Ω u = IsKleinGordonSolOn sgPotential Ω u := (rfl)

@[simp]
theorem isSineGordonSolOn_iff (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) :
    IsSineGordonSolOn Ω u ↔
      ∀ x t, (x, t) ∈ Ω →
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
        deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
          deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + Real.sin (u x t) = 0 := by
  simp only [IsSineGordonSolOn, isKleinGordonSolOn_iff, deriv_sgPotential]
  refine forall₃_congr fun x t _ ↦ ?_
  have hV : DifferentiableAt ℝ sgPotential (u x t) :=
    (hasDerivAt_sgPotential (u x t)).differentiableAt
  tauto

/-- Global classical solution of the Sine–Gordon equation `u_tt - u_xx + sin u = 0`. -/
def IsSineGordonSol (u : ℝ → ℝ → ℝ) : Prop :=
  IsKleinGordonSol sgPotential u

theorem isSineGordonSol_def (u : ℝ → ℝ → ℝ) :
    IsSineGordonSol u = IsKleinGordonSol sgPotential u := (rfl)

@[simp]
theorem isSineGordonSol_iff (u : ℝ → ℝ → ℝ) :
    IsSineGordonSol u ↔ IsSineGordonSolOn Set.univ u := (Iff.rfl)

/-- Classical solution of the `φ⁴` equation `u_tt - u_xx - 2 u (1 - u²) = 0` on `Ω`. -/
def IsPhi4SolOn (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) : Prop :=
  IsKleinGordonSolOn phi4Potential Ω u

theorem isPhi4SolOn_def (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) :
    IsPhi4SolOn Ω u = IsKleinGordonSolOn phi4Potential Ω u := (rfl)

@[simp]
theorem isPhi4SolOn_iff (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) :
    IsPhi4SolOn Ω u ↔
      ∀ x t, (x, t) ∈ Ω →
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
        deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
          deriv (fun y ↦ deriv (fun z ↦ u z t) y) x -
          2 * u x t * (1 - u x t ^ 2) = 0 := by
  simp only [IsPhi4SolOn, isKleinGordonSolOn_iff, deriv_phi4Potential]
  refine forall₃_congr fun x t _ ↦ ?_
  have hV : DifferentiableAt ℝ phi4Potential (u x t) :=
    (hasDerivAt_phi4Potential (u x t)).differentiableAt
  constructor
  · rintro ⟨h1, h2, h3, h4, _, heq⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    linarith
  · rintro ⟨h1, h2, h3, h4, heq⟩
    refine ⟨h1, h2, h3, h4, hV, ?_⟩
    linarith

/-- Global classical solution of the `φ⁴` equation `u_tt - u_xx - 2 u (1 - u²) = 0`. -/
def IsPhi4Sol (u : ℝ → ℝ → ℝ) : Prop :=
  IsKleinGordonSol phi4Potential u

theorem isPhi4Sol_def (u : ℝ → ℝ → ℝ) :
    IsPhi4Sol u = IsKleinGordonSol phi4Potential u := (rfl)

@[simp]
theorem isPhi4Sol_iff (u : ℝ → ℝ → ℝ) :
    IsPhi4Sol u ↔ IsPhi4SolOn Set.univ u := (Iff.rfl)

/-- Domain monotonicity for classical Klein–Gordon solutions. -/
theorem IsKleinGordonSolOn.mono {V : ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ}
    (h : IsKleinGordonSolOn V Ω₂ u) (hΩ : Ω₁ ⊆ Ω₂) : IsKleinGordonSolOn V Ω₁ u :=
  fun x t ht ↦ h x t (hΩ ht)

/-- Constructive `HasDerivAt` criterion for `IsKleinGordonSolOn`. -/
theorem isKleinGordonSolOn_of_hasDerivAt {V : ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ}
    {ux uxx ut utt V' : ℝ → ℝ → ℝ}
    (hux : ∀ x t, (x, t) ∈ Ω → HasDerivAt (fun y ↦ u y t) (ux x t) x)
    (huxx : ∀ x t, (x, t) ∈ Ω →
      HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) (uxx x t) x)
    (hut : ∀ x t, (x, t) ∈ Ω → HasDerivAt (fun s ↦ u x s) (ut x t) t)
    (hutt : ∀ x t, (x, t) ∈ Ω →
      HasDerivAt (fun s ↦ deriv (fun r ↦ u x r) s) (utt x t) t)
    (hV : ∀ x t, (x, t) ∈ Ω → HasDerivAt V (V' x t) (u x t))
    (hpde : ∀ x t, (x, t) ∈ Ω → utt x t - uxx x t + V' x t = 0) :
    IsKleinGordonSolOn V Ω u := by
  intro x t ht
  refine ⟨(hux x t ht).differentiableAt, (huxx x t ht).differentiableAt,
    (hut x t ht).differentiableAt, (hutt x t ht).differentiableAt,
    (hV x t ht).differentiableAt, ?_⟩
  rw [(hutt x t ht).deriv, (huxx x t ht).deriv, (hV x t ht).deriv]
  exact hpde x t ht

/-- Classical solution of the linearised Sine–Gordon equation `u_tt - u_xx + u = 0` for
complex-valued fields `u : ℝ → ℝ → ℂ`. -/
def IsLinearizedSGSol (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ,
    DifferentiableAt ℝ (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
    deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + u x t = 0

theorem isLinearizedSGSol_def (u : ℝ → ℝ → ℂ) :
    IsLinearizedSGSol u =
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
        deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
          deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + u x t = 0 := (rfl)

@[simp]
theorem isLinearizedSGSol_iff (u : ℝ → ℝ → ℂ) :
    IsLinearizedSGSol u ↔
      ∀ x t : ℝ,
        DifferentiableAt ℝ (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x ∧
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
        deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
          deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + u x t = 0 := (Iff.rfl)

end PDEPredicates

/-! ### Kink/Antikink Boundaries and Field Observables -/

section KinksAndObservables

/-- Kink asymptotic boundary condition: `u(x, t) → u₀` as `x → -∞` and `u(x, t) → u₁` as
`x → +∞` at every time `t`. -/
def IsKinkBoundary (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) : Prop :=
  ∀ t : ℝ,
    Filter.Tendsto (fun x ↦ u x t) Filter.atBot (nhds u₀) ∧
    Filter.Tendsto (fun x ↦ u x t) Filter.atTop (nhds u₁)

theorem isKinkBoundary_def (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsKinkBoundary u u₀ u₁ =
      ∀ t : ℝ,
        Filter.Tendsto (fun x ↦ u x t) Filter.atBot (nhds u₀) ∧
        Filter.Tendsto (fun x ↦ u x t) Filter.atTop (nhds u₁) := (rfl)

@[simp]
theorem isKinkBoundary_iff (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsKinkBoundary u u₀ u₁ ↔
      ∀ t : ℝ,
        Filter.Tendsto (fun x ↦ u x t) Filter.atBot (nhds u₀) ∧
        Filter.Tendsto (fun x ↦ u x t) Filter.atTop (nhds u₁) := (Iff.rfl)

/-- Antikink asymptotic boundary condition: `u(x, t) → u₁` as `x → -∞` and `u(x, t) → u₀` as
`x → +∞` at every time `t`. -/
def IsAntikinkBoundary (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) : Prop :=
  ∀ t : ℝ,
    Filter.Tendsto (fun x ↦ u x t) Filter.atBot (nhds u₁) ∧
    Filter.Tendsto (fun x ↦ u x t) Filter.atTop (nhds u₀)

theorem isAntikinkBoundary_def (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsAntikinkBoundary u u₀ u₁ =
      ∀ t : ℝ,
        Filter.Tendsto (fun x ↦ u x t) Filter.atBot (nhds u₁) ∧
        Filter.Tendsto (fun x ↦ u x t) Filter.atTop (nhds u₀) := (rfl)

@[simp]
theorem isAntikinkBoundary_iff (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsAntikinkBoundary u u₀ u₁ ↔
      ∀ t : ℝ,
        Filter.Tendsto (fun x ↦ u x t) Filter.atBot (nhds u₁) ∧
        Filter.Tendsto (fun x ↦ u x t) Filter.atTop (nhds u₀) := (Iff.rfl)

/-- A kink solution of the Klein–Gordon equation with potential `V` between neighbouring vacua
`u₀ < u₁`. -/
def IsKink (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) : Prop :=
  AreNeighbouringVacua V u₀ u₁ ∧ IsKleinGordonSol V u ∧ IsKinkBoundary u u₀ u₁

theorem isKink_def (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsKink V u u₀ u₁ =
      (AreNeighbouringVacua V u₀ u₁ ∧ IsKleinGordonSol V u ∧ IsKinkBoundary u u₀ u₁) := (rfl)

@[simp]
theorem isKink_iff (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsKink V u u₀ u₁ ↔
      AreNeighbouringVacua V u₀ u₁ ∧ IsKleinGordonSol V u ∧ IsKinkBoundary u u₀ u₁ := (Iff.rfl)

/-- An antikink solution of the Klein–Gordon equation with potential `V` between neighbouring vacua
`u₀ < u₁`. -/
def IsAntikink (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) : Prop :=
  AreNeighbouringVacua V u₀ u₁ ∧ IsKleinGordonSol V u ∧ IsAntikinkBoundary u u₀ u₁

theorem isAntikink_def (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsAntikink V u u₀ u₁ =
      (AreNeighbouringVacua V u₀ u₁ ∧ IsKleinGordonSol V u ∧ IsAntikinkBoundary u u₀ u₁) := (rfl)

@[simp]
theorem isAntikink_iff (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (u₀ u₁ : ℝ) :
    IsAntikink V u u₀ u₁ ↔
      AreNeighbouringVacua V u₀ u₁ ∧ IsKleinGordonSol V u ∧ IsAntikinkBoundary u u₀ u₁ := (Iff.rfl)

/-- Spatial reflection `u_K̄(x, t) = u_K(-x, t)` turning a kink into an antikink. -/
def reflectX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u (-x) t

theorem reflectX_def (u : ℝ → ℝ → ℝ) (x t : ℝ) : reflectX u x t = u (-x) t := (rfl)

@[simp]
theorem reflectX_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) : reflectX u x t = u (-x) t := (rfl)

@[simp]
theorem reflectX_reflectX (u : ℝ → ℝ → ℝ) : reflectX (reflectX u) = u := by
  ext x t
  simp

/-- Energy density `ℰ(x, t) = (u_t² + u_x²) / 2 + V(u)` of a field `u` (eq. \eqref{engden}). -/
def energyDensity (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv (fun s ↦ u x s) t) ^ 2 +
    (1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 + V (u x t)

theorem energyDensity_def (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    energyDensity V u x t =
      (1 / 2 : ℝ) * (deriv (fun s ↦ u x s) t) ^ 2 +
        (1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 + V (u x t) := (rfl)

@[simp]
theorem energyDensity_apply (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    energyDensity V u x t =
      (1 / 2 : ℝ) * (deriv (fun s ↦ u x s) t) ^ 2 +
        (1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x) ^ 2 + V (u x t) := (rfl)

/-- Total energy `E(t) = ∫_{-∞}^∞ ℰ(x, t) dx` at time `t` (eq. \eqref{energy}). -/
def totalEnergy (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, energyDensity V u x t

theorem totalEnergy_def (V : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    totalEnergy V u t = ∫ x : ℝ, energyDensity V u x t := (rfl)

/-- Momentum density `-u_t u_x` of a field `u`. -/
def momentumDensity (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -(deriv (fun s ↦ u x s) t * deriv (fun y ↦ u y t) x)

theorem momentumDensity_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    momentumDensity u x t = -(deriv (fun s ↦ u x s) t * deriv (fun y ↦ u y t) x) := (rfl)

@[simp]
theorem momentumDensity_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    momentumDensity u x t = -(deriv (fun s ↦ u x s) t * deriv (fun y ↦ u y t) x) := (rfl)

/-- Total momentum `P(t) = -∫_{-∞}^∞ u_t u_x dx` at time `t` (eq. \eqref{mom}). -/
def totalMomentum (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, momentumDensity u x t

theorem totalMomentum_def (u : ℝ → ℝ → ℝ) (t : ℝ) :
    totalMomentum u t = ∫ x : ℝ, momentumDensity u x t := (rfl)

/-- Topological charge `N = (2π)⁻¹ ∫_{-∞}^∞ u_x dx` (eq. \eqref{topcharge}). -/
def topologicalCharge (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x : ℝ, deriv (fun y ↦ u y t) x

theorem topologicalCharge_def (u : ℝ → ℝ → ℝ) (t : ℝ) :
    topologicalCharge u t = (2 * Real.pi)⁻¹ * ∫ x : ℝ, deriv (fun y ↦ u y t) x := (rfl)

/-- The relativistic Lorentz factor `γ = (1 - v²)⁻¹/²` (eq. \eqref{gamma}). -/
def lorentzGamma (v : ℝ) : ℝ :=
  (Real.sqrt (1 - v ^ 2))⁻¹

theorem lorentzGamma_def (v : ℝ) : lorentzGamma v = (Real.sqrt (1 - v ^ 2))⁻¹ := (rfl)

/-- Lorentz transformation of a field `u(x, t)` with velocity `v ∈ (-1, 1)` (eq. \eqref{lortrans}):
`ū(x, t) = u(γ (x - v t), γ (t - v x))`. -/
def lorentzBoostField (v : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u (lorentzGamma v * (x - v * t)) (lorentzGamma v * (t - v * x))

theorem lorentzBoostField_def (v : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    lorentzBoostField v u x t =
      u (lorentzGamma v * (x - v * t)) (lorentzGamma v * (t - v * x)) := (rfl)

@[simp]
theorem lorentzBoostField_apply (v : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    lorentzBoostField v u x t =
      u (lorentzGamma v * (x - v * t)) (lorentzGamma v * (t - v * x)) := (rfl)

end KinksAndObservables

end Papers.arxiv_2103_12916
