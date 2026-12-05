module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for the Deterministic and Stochastic SIRS COVID-19 Model

This module defines the parameter space, state space, vector fields, equilibrium points,
reproduction numbers, Jacobian matrices, and threshold functionals for the deterministic and
Lévy-jump-perturbed SIRS COVID-19 epidemic model (`arXiv:2112.14876`).

## Main declarations

* `SIRParams`: model rate parameters `(θ, ξ, η, γ, ρ)`, with positivity and nonnegativity
  predicates `SIRParams.IsPos` and `SIRParams.IsNonneg`.
* `sirVec`, `nonnegOrthant3`, `posOrthant3`, `totalPop`: canonical `Fin 3 → ℝ` state vectors and
  orthant regions.
* `sirFieldWith`, `sirField`: deterministic SIRS vector field with effective contact rate `ξEff`
  (for inter-jump dynamics) and nominal rate `p.ξ`.
* `SIRParams.basicRepro`, `SIRParams.dfe`, `SIRParams.endemicEquil`, `SIRParams.dfeJacobian`,
  `SIRParams.ngmF`, `SIRParams.ngmV`: equilibria, deterministic basic reproduction number `ψ₀`,
  Jacobian at the disease-free equilibrium, and next-generation matrices.
* `IsPaperAssumption1`, `jumpLogDrift`, `paperPhi`, `paperStochRepro`, `stochRepro`, `paperSStar`,
  `paperIStar`, `paperRStar`, `stochEndemicI`, `stochEndemicR`, `stochPersistSLower`: stochastic
  jump-threshold functionals and persistence bounds.
* `paperExtinctionParams`, `paperPersistenceParams`, `paperEliminationParams`: concrete parameter
  configurations from Section 5 and associated elimination/persistence witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2112_14876

/-! ### 1. State Space and Orthants on `Fin 3 → ℝ` -/

/-- Constructs a three-compartment state vector `(S, I, R)` in `Fin 3 → ℝ`. -/
def sirVec (S I R : ℝ) : Fin 3 → ℝ
  | 0 => S
  | 1 => I
  | 2 => R

/-- Defining equation for `sirVec`. -/
theorem sirVec_def (S I R : ℝ) :
    sirVec S I R = (fun i : Fin 3 ↦ match i with | 0 => S | 1 => I | 2 => R) := rfl

@[simp] theorem sirVec_zero (S I R : ℝ) : sirVec S I R 0 = S := rfl
@[simp] theorem sirVec_one (S I R : ℝ) : sirVec S I R 1 = I := rfl
@[simp] theorem sirVec_two (S I R : ℝ) : sirVec S I R 2 = R := rfl

/-- Eta expansion of any `x : Fin 3 → ℝ` as `sirVec (x 0) (x 1) (x 2)`. -/
@[simp]
theorem sirVec_eta (x : Fin 3 → ℝ) : sirVec (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

/-- Total population `S + I + R` of a compartment state `x : Fin 3 → ℝ`. -/
def totalPop (x : Fin 3 → ℝ) : ℝ := x 0 + x 1 + x 2

/-- Defining equation for `totalPop`. -/
theorem totalPop_def (x : Fin 3 → ℝ) : totalPop x = x 0 + x 1 + x 2 := rfl

@[simp]
theorem totalPop_sirVec (S I R : ℝ) : totalPop (sirVec S I R) = S + I + R := rfl

/-- The closed nonnegative orthant `ℝ₊³ = {x ∈ ℝ³ | S ≥ 0, I ≥ 0, R ≥ 0}`. -/
def nonnegOrthant3 : Set (Fin 3 → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Defining equation for `nonnegOrthant3`. -/
theorem nonnegOrthant3_def : nonnegOrthant3 = {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i} := rfl

@[simp, grind =]
theorem mem_nonnegOrthant3_iff {x : Fin 3 → ℝ} : x ∈ nonnegOrthant3 ↔ ∀ i, 0 ≤ x i := Iff.rfl

theorem sirVec_mem_nonnegOrthant3_iff {S I R : ℝ} :
    sirVec S I R ∈ nonnegOrthant3 ↔ 0 ≤ S ∧ 0 ≤ I ∧ 0 ≤ R :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨hS, hI, hR⟩ i ↦ by fin_cases i <;> assumption⟩

/-- The open positive orthant `{x ∈ ℝ³ | S > 0, I > 0, R > 0}`. -/
def posOrthant3 : Set (Fin 3 → ℝ) := {x | ∀ i, 0 < x i}

/-- Defining equation for `posOrthant3`. -/
theorem posOrthant3_def : posOrthant3 = {x : Fin 3 → ℝ | ∀ i, 0 < x i} := rfl

@[simp, grind =]
theorem mem_posOrthant3_iff {x : Fin 3 → ℝ} : x ∈ posOrthant3 ↔ ∀ i, 0 < x i := Iff.rfl

theorem sirVec_mem_posOrthant3_iff {S I R : ℝ} :
    sirVec S I R ∈ posOrthant3 ↔ 0 < S ∧ 0 < I ∧ 0 < R :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨hS, hI, hR⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Every point of `posOrthant3` lies in `nonnegOrthant3`. -/
theorem posOrthant3_subset_nonnegOrthant3 : posOrthant3 ⊆ nonnegOrthant3 :=
  fun _ hx i ↦ (hx i).le

/-- `nonnegOrthant3` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_nonnegOrthant3 : IsClosed nonnegOrthant3 := by
  have heq : nonnegOrthant3 = ⋂ i : Fin 3, (fun x : Fin 3 → ℝ ↦ x i) ⁻¹' Ici 0 := by
    ext x; simp [mem_nonnegOrthant3_iff]
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

/-- `posOrthant3` is open in `Fin 3 → ℝ`. -/
theorem isOpen_posOrthant3 : IsOpen posOrthant3 := by
  have heq : posOrthant3 = ⋂ i : Fin 3, (fun x : Fin 3 → ℝ ↦ x i) ⁻¹' Ioi 0 := by
    ext x; simp [mem_posOrthant3_iff]
  exact heq ▸ isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- Every coordinate of `x ∈ nonnegOrthant3` is bounded by `totalPop x`. -/
theorem coord_le_totalPop_of_mem_nonnegOrthant3 {x : Fin 3 → ℝ}
    (hx : x ∈ nonnegOrthant3) (i : Fin 3) : x i ≤ totalPop x := by
  rw [totalPop_def]
  fin_cases i <;> dsimp <;> linarith [hx 0, hx 1, hx 2]

/-- Every coordinate of `x ∈ posOrthant3` is strictly less than `totalPop x`. -/
theorem coord_lt_totalPop_of_mem_posOrthant3 {x : Fin 3 → ℝ}
    (hx : x ∈ posOrthant3) (i : Fin 3) : x i < totalPop x := by
  rw [totalPop_def]
  fin_cases i <;> dsimp <;> linarith [hx 0, hx 1, hx 2]

/-! ### 2. SIRS Rate Parameters and Deterministic Vector Field -/

/-- Rate parameters of the SIRS COVID-19 model: enrollment rate `θ`, contact rate `ξ`,
mortality/emigration rate `η`, recovery rate `γ`, and relapse rate `ρ`. -/
@[ext]
structure SIRParams where
  /-- Enrollment rate into the susceptible compartment. -/
  θ : ℝ
  /-- Disease transmission (contact) rate. -/
  ξ : ℝ
  /-- Natural/disease outgoing rate from each compartment. -/
  η : ℝ
  /-- Recovery rate from infectious to recovered. -/
  γ : ℝ
  /-- Relapse rate from recovered to susceptible. -/
  ρ : ℝ

namespace SIRParams

/-- Nonnegativity of rate parameters with strictly positive mortality `η > 0`. -/
def IsNonneg (p : SIRParams) : Prop :=
  0 ≤ p.θ ∧ 0 ≤ p.ξ ∧ 0 < p.η ∧ 0 ≤ p.γ ∧ 0 ≤ p.ρ

/-- Defining equation for `SIRParams.IsNonneg`. -/
theorem isNonneg_def (p : SIRParams) :
    p.IsNonneg = (0 ≤ p.θ ∧ 0 ≤ p.ξ ∧ 0 < p.η ∧ 0 ≤ p.γ ∧ 0 ≤ p.ρ) := rfl

@[simp, grind =]
theorem isNonneg_iff {p : SIRParams} :
    p.IsNonneg ↔ 0 ≤ p.θ ∧ 0 ≤ p.ξ ∧ 0 < p.η ∧ 0 ≤ p.γ ∧ 0 ≤ p.ρ := Iff.rfl

/-- Strict positivity of all five rate parameters. -/
def IsPos (p : SIRParams) : Prop :=
  0 < p.θ ∧ 0 < p.ξ ∧ 0 < p.η ∧ 0 < p.γ ∧ 0 < p.ρ

/-- Defining equation for `SIRParams.IsPos`. -/
theorem isPos_def (p : SIRParams) :
    p.IsPos = (0 < p.θ ∧ 0 < p.ξ ∧ 0 < p.η ∧ 0 < p.γ ∧ 0 < p.ρ) := rfl

@[simp, grind =]
theorem isPos_iff {p : SIRParams} :
    p.IsPos ↔ 0 < p.θ ∧ 0 < p.ξ ∧ 0 < p.η ∧ 0 < p.γ ∧ 0 < p.ρ := Iff.rfl

theorem IsPos.isNonneg {p : SIRParams} (hp : p.IsPos) : p.IsNonneg :=
  ⟨hp.1.le, hp.2.1.le, hp.2.2.1, hp.2.2.2.1.le, hp.2.2.2.2.le⟩

theorem IsPos.θ_pos {p : SIRParams} (hp : p.IsPos) : 0 < p.θ := hp.1
theorem IsPos.ξ_pos {p : SIRParams} (hp : p.IsPos) : 0 < p.ξ := hp.2.1
theorem IsPos.η_pos {p : SIRParams} (hp : p.IsPos) : 0 < p.η := hp.2.2.1
theorem IsPos.γ_pos {p : SIRParams} (hp : p.IsPos) : 0 < p.γ := hp.2.2.2.1
theorem IsPos.ρ_pos {p : SIRParams} (hp : p.IsPos) : 0 < p.ρ := hp.2.2.2.2

end SIRParams

/-- SIRS ODE vector field with effective contact rate `ξEff` (allowing compensated jump drift
`ξ - ∫ ε dν` as well as nominal `p.ξ`). -/
def sirFieldWith (p : SIRParams) (ξEff : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sirVec
    (p.θ - ξEff * x 0 * x 1 - p.η * x 0 + p.ρ * x 2)
    (ξEff * x 0 * x 1 - (p.η + p.γ) * x 1)
    (p.γ * x 1 - (p.η + p.ρ) * x 2)

/-- Defining equation for `sirFieldWith`. -/
theorem sirFieldWith_def (p : SIRParams) (ξEff : ℝ) (x : Fin 3 → ℝ) :
    sirFieldWith p ξEff x = sirVec
      (p.θ - ξEff * x 0 * x 1 - p.η * x 0 + p.ρ * x 2)
      (ξEff * x 0 * x 1 - (p.η + p.γ) * x 1)
      (p.γ * x 1 - (p.η + p.ρ) * x 2) := rfl

@[simp]
theorem sirFieldWith_zero (p : SIRParams) (ξEff : ℝ) (x : Fin 3 → ℝ) :
    sirFieldWith p ξEff x 0 = p.θ - ξEff * x 0 * x 1 - p.η * x 0 + p.ρ * x 2 := rfl

@[simp]
theorem sirFieldWith_one (p : SIRParams) (ξEff : ℝ) (x : Fin 3 → ℝ) :
    sirFieldWith p ξEff x 1 = ξEff * x 0 * x 1 - (p.η + p.γ) * x 1 := rfl

@[simp]
theorem sirFieldWith_two (p : SIRParams) (ξEff : ℝ) (x : Fin 3 → ℝ) :
    sirFieldWith p ξEff x 2 = p.γ * x 1 - (p.η + p.ρ) * x 2 := rfl

@[simp]
theorem totalPop_sirFieldWith (p : SIRParams) (ξEff : ℝ) (x : Fin 3 → ℝ) :
    totalPop (sirFieldWith p ξEff x) = p.θ - p.η * totalPop x := by
  simp only [totalPop_def, sirFieldWith_zero, sirFieldWith_one, sirFieldWith_two]
  ring

/-- The deterministic COVID-19 SIRS vector field (`\label{CV-deter}`). -/
def sirField (p : SIRParams) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sirFieldWith p p.ξ x

/-- Defining equation for `sirField`. -/
theorem sirField_def (p : SIRParams) (x : Fin 3 → ℝ) :
    sirField p x = sirFieldWith p p.ξ x := rfl

@[simp]
theorem sirField_zero (p : SIRParams) (x : Fin 3 → ℝ) :
    sirField p x 0 = p.θ - p.ξ * x 0 * x 1 - p.η * x 0 + p.ρ * x 2 := rfl

@[simp]
theorem sirField_one (p : SIRParams) (x : Fin 3 → ℝ) :
    sirField p x 1 = p.ξ * x 0 * x 1 - (p.η + p.γ) * x 1 := rfl

@[simp]
theorem sirField_two (p : SIRParams) (x : Fin 3 → ℝ) :
    sirField p x 2 = p.γ * x 1 - (p.η + p.ρ) * x 2 := rfl

/-! ### 3. Equilibria, Reproduction Number, Jacobian, and NGM Matrices -/

namespace SIRParams

/-- Deterministic basic reproduction number `ψ₀ = ξ θ / (η (γ + η))` (`\label{eq:11}`). -/
def basicRepro (p : SIRParams) : ℝ :=
  p.ξ * p.θ / (p.η * (p.η + p.γ))

/-- Defining equation for `SIRParams.basicRepro`. -/
theorem basicRepro_def (p : SIRParams) :
    p.basicRepro = p.ξ * p.θ / (p.η * (p.η + p.γ)) := rfl

/-- Disease-free equilibrium `E₀ = (θ / η, 0, 0)`. -/
def dfe (p : SIRParams) : Fin 3 → ℝ :=
  sirVec (p.θ / p.η) 0 0

/-- Defining equation for `SIRParams.dfe`. -/
theorem dfe_def (p : SIRParams) : p.dfe = sirVec (p.θ / p.η) 0 0 := rfl

@[simp] theorem dfe_zero (p : SIRParams) : p.dfe 0 = p.θ / p.η := rfl
@[simp] theorem dfe_one (p : SIRParams) : p.dfe 1 = 0 := rfl
@[simp] theorem dfe_two (p : SIRParams) : p.dfe 2 = 0 := rfl

/-- Positive endemic equilibrium `E₊ = (S₊, I₊, R₊)` (`Section 3.2`). -/
def endemicEquil (p : SIRParams) : Fin 3 → ℝ :=
  sirVec
    ((p.η + p.γ) / p.ξ)
    ((p.η + p.ρ) * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (p.basicRepro - 1))
    (p.γ * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (p.basicRepro - 1))

/-- Defining equation for `SIRParams.endemicEquil`. -/
theorem endemicEquil_def (p : SIRParams) :
    p.endemicEquil = sirVec
      ((p.η + p.γ) / p.ξ)
      ((p.η + p.ρ) * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (p.basicRepro - 1))
      (p.γ * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (p.basicRepro - 1)) := rfl

@[simp]
theorem endemicEquil_zero (p : SIRParams) : p.endemicEquil 0 = (p.η + p.γ) / p.ξ := rfl

@[simp]
theorem endemicEquil_one (p : SIRParams) :
    p.endemicEquil 1 =
      (p.η + p.ρ) * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (p.basicRepro - 1) := rfl

@[simp]
theorem endemicEquil_two (p : SIRParams) :
    p.endemicEquil 2 =
      p.γ * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (p.basicRepro - 1) := rfl

/-- Full Jacobian matrix `J(x)` of `sirField p` at `x : Fin 3 → ℝ` (`\label{eq:j1}`). -/
def jacobian (p : SIRParams) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -p.η - p.ξ * x 1
    | 0, 1 => -(p.ξ * x 0)
    | 0, 2 => p.ρ
    | 1, 0 => p.ξ * x 1
    | 1, 1 => p.ξ * x 0 - (p.η + p.γ)
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => p.γ
    | 2, 2 => -(p.ρ + p.η)

/-- Defining equation for `SIRParams.jacobian`. -/
theorem jacobian_def (p : SIRParams) (x : Fin 3 → ℝ) :
    p.jacobian x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -p.η - p.ξ * x 1
      | 0, 1 => -(p.ξ * x 0)
      | 0, 2 => p.ρ
      | 1, 0 => p.ξ * x 1
      | 1, 1 => p.ξ * x 0 - (p.η + p.γ)
      | 1, 2 => 0
      | 2, 0 => 0
      | 2, 1 => p.γ
      | 2, 2 => -(p.ρ + p.η) := rfl

/-- Jacobian matrix `J(E₀)` at the disease-free equilibrium `p.dfe`. -/
def dfeJacobian (p : SIRParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  p.jacobian p.dfe

/-- Defining equation for `SIRParams.dfeJacobian`. -/
theorem dfeJacobian_def (p : SIRParams) : p.dfeJacobian = p.jacobian p.dfe := rfl

/-- Next-generation infection Jacobian `F` for `(I, S)` at `E₀` (`Section 3.1`). -/
def ngmF (p : SIRParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p.ξ * p.θ / p.η
    | _, _ => 0

/-- Next-generation transition Jacobian `V` for `(I, S)` at `E₀` (`Section 3.1`). -/
def ngmV (p : SIRParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p.η + p.γ
    | 0, 1 => 0
    | 1, 0 => p.ξ * p.θ / p.η
    | 1, 1 => p.η

/-- Defining equation for `SIRParams.ngmF`. -/
theorem ngmF_def (p : SIRParams) :
    p.ngmF = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => p.ξ * p.θ / p.η
      | _, _ => 0 := rfl

/-- Defining equation for `SIRParams.ngmV`. -/
theorem ngmV_def (p : SIRParams) :
    p.ngmV = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => p.η + p.γ
      | 0, 1 => 0
      | 1, 0 => p.ξ * p.θ / p.η
      | 1, 1 => p.η := rfl

end SIRParams

/-! ### 4. Stochastic Jump Functional, Paper Thresholds, and Corrected Thresholds -/

section StochasticDefs

variable {Z : Type*} [MeasurableSpace Z]

/-- Assumption 1 of the paper (`\label{as1}`): `ε` is measurable, bounded, satisfies `ε u > -1`
everywhere, and `∫ (log (1 + ε u)) ^ 2 ∂ν < K` for some `K > 0`. -/
def IsPaperAssumption1 (ν : Measure Z) (ε : Z → ℝ) : Prop :=
  Measurable ε ∧ (∃ B : ℝ, ∀ u, |ε u| ≤ B) ∧ (∀ u, -1 < ε u) ∧
    ∃ K > 0, Integrable (fun u ↦ (Real.log (1 + ε u)) ^ 2) ν ∧
      ∫ u, (Real.log (1 + ε u)) ^ 2 ∂ν < K

/-- Defining equation for `IsPaperAssumption1`. -/
theorem isPaperAssumption1_def (ν : Measure Z) (ε : Z → ℝ) :
    IsPaperAssumption1 ν ε = (Measurable ε ∧ (∃ B : ℝ, ∀ u, |ε u| ≤ B) ∧ (∀ u, -1 < ε u) ∧
      ∃ K > 0, Integrable (fun u ↦ (Real.log (1 + ε u)) ^ 2) ν ∧
        ∫ u, (Real.log (1 + ε u)) ^ 2 ∂ν < K) := rfl

/-- Uniform jump-positivity bound on the invariant set `{totalPop ≤ M}`: there exists `B` with
`0 ≤ B`, `B * M < 1`, and `∀ u, |ε u| ≤ B`, ensuring both `1 - ε u * I > 0` and `1 + ε u * S > 0`
at every jump along solutions starting with `totalPop x₀ ≤ M`. -/
def HasJumpPositivityBound (ε : Z → ℝ) (M : ℝ) : Prop :=
  Measurable ε ∧ ∃ B : ℝ, 0 ≤ B ∧ B * M < 1 ∧ ∀ u, |ε u| ≤ B

/-- Defining equation for `HasJumpPositivityBound`. -/
theorem hasJumpPositivityBound_def (ε : Z → ℝ) (M : ℝ) :
    HasJumpPositivityBound ε M =
      (Measurable ε ∧ ∃ B : ℝ, 0 ≤ B ∧ B * M < 1 ∧ ∀ u, |ε u| ≤ B) := rfl

@[simp, grind =]
theorem hasJumpPositivityBound_iff {ε : Z → ℝ} {M : ℝ} :
    HasJumpPositivityBound ε M ↔
      Measurable ε ∧ ∃ B : ℝ, 0 ≤ B ∧ B * M < 1 ∧ ∀ u, |ε u| ≤ B := Iff.rfl

/-- Itô jump drift integral `s ↦ ∫ u, (log (1 + ε u * s) - ε u * s) ∂ν`. -/
noncomputable def jumpLogDrift (ν : Measure Z) (ε : Z → ℝ) (s : ℝ) : ℝ :=
  ∫ u, (Real.log (1 + ε u * s) - ε u * s) ∂ν

/-- Defining equation for `jumpLogDrift`. -/
theorem jumpLogDrift_def (ν : Measure Z) (ε : Z → ℝ) (s : ℝ) :
    jumpLogDrift ν ε s = ∫ u, (Real.log (1 + ε u * s) - ε u * s) ∂ν := rfl

/-- The jump-drift integral `φ = ∫ (log (1 + ε u * (θ / η)) - ε u * (θ / η)) dν` evaluated at
the disease-free susceptible level `θ / η`. -/
noncomputable def paperPhi (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) : ℝ :=
  jumpLogDrift ν ε (p.θ / p.η)

/-- Defining equation for `paperPhi`. -/
theorem paperPhi_def (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) :
    paperPhi p ν ε = jumpLogDrift ν ε (p.θ / p.η) := rfl

/-- The paper's sign-reversed stochastic threshold formula `\label{P}`:
`ψ = ψ₀ - φ / (η + γ)`. -/
noncomputable def paperStochRepro (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) : ℝ :=
  p.basicRepro - paperPhi p ν ε / (p.η + p.γ)

/-- Defining equation for `paperStochRepro`. -/
theorem paperStochRepro_def (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) :
    paperStochRepro p ν ε = p.basicRepro - paperPhi p ν ε / (p.η + p.γ) := rfl

/-- Corrected stochastic reproduction threshold `ψ_corr = ψ₀ + φ / (η + γ) ≤ ψ₀` obtained from
the exact Itô formula for `log I_t`. -/
noncomputable def stochRepro (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) : ℝ :=
  p.basicRepro + paperPhi p ν ε / (p.η + p.γ)

/-- Defining equation for `stochRepro`. -/
theorem stochRepro_def (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) :
    stochRepro p ν ε = p.basicRepro + paperPhi p ν ε / (p.η + p.γ) := rfl

/-- The paper's persistence value `I^⋆ = (η + γ)(ψ - 1)` from Theorem 7 (`\label{persis-thr}`). -/
def paperIStar (p : SIRParams) (ψ : ℝ) : ℝ :=
  (p.η + p.γ) * (ψ - 1)

/-- The paper's persistence value `S^⋆ = θ/η - ((η+γ+ρ)/(η+ρ))(η+γ)(ψ - 1)`. -/
def paperSStar (p : SIRParams) (ψ : ℝ) : ℝ :=
  p.θ / p.η - ((p.η + p.γ + p.ρ) / (p.η + p.ρ)) * (p.η + p.γ) * (ψ - 1)

/-- The paper's persistence value `R^⋆ = (γ/(η+ρ))(η+γ)(ψ - 1)`. -/
def paperRStar (p : SIRParams) (ψ : ℝ) : ℝ :=
  (p.γ / (p.η + p.ρ)) * (p.η + p.γ) * (ψ - 1)

/-- Repaired asymptotic time-average lower bound for `I_t` when `stochRepro > 1`. -/
noncomputable def stochEndemicI (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) : ℝ :=
  (p.η + p.ρ) * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (stochRepro p ν ε - 1)

/-- Repaired asymptotic time-average lower bound for `R_t` when `stochRepro > 1`. -/
noncomputable def stochEndemicR (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) : ℝ :=
  p.γ * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (stochRepro p ν ε - 1)

/-- Repaired asymptotic time-average lower bound `θ / (η + ξ θ / η)` for `S_t`. -/
def stochPersistSLower (p : SIRParams) : ℝ :=
  p.θ / (p.η + p.ξ * p.θ / p.η)

theorem paperIStar_def (p : SIRParams) (ψ : ℝ) :
    paperIStar p ψ = (p.η + p.γ) * (ψ - 1) := rfl

theorem paperSStar_def (p : SIRParams) (ψ : ℝ) :
    paperSStar p ψ =
      p.θ / p.η - ((p.η + p.γ + p.ρ) / (p.η + p.ρ)) * (p.η + p.γ) * (ψ - 1) := rfl

theorem paperRStar_def (p : SIRParams) (ψ : ℝ) :
    paperRStar p ψ = (p.γ / (p.η + p.ρ)) * (p.η + p.γ) * (ψ - 1) := rfl

theorem stochEndemicI_def (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) :
    stochEndemicI p ν ε =
      (p.η + p.ρ) * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (stochRepro p ν ε - 1) := rfl

theorem stochEndemicR_def (p : SIRParams) (ν : Measure Z) (ε : Z → ℝ) :
    stochEndemicR p ν ε =
      p.γ * (p.η + p.γ) / (p.ξ * (p.η + p.ρ + p.γ)) * (stochRepro p ν ε - 1) := rfl

theorem stochPersistSLower_def (p : SIRParams) :
    stochPersistSLower p = p.θ / (p.η + p.ξ * p.θ / p.η) := rfl

end StochasticDefs

/-! ### 5. Section 5 Parameter Instantiations -/

/-- Section 5 extinction-regime parameter vector: `θ = 0.0073, ξ = 0.003, η = 0.001, γ = 0.02,
ρ = 0.01`, with `ψ₀ = 73 / 70 > 1`. -/
def paperExtinctionParams : SIRParams where
  θ := 73 / 10000
  ξ := 3 / 1000
  η := 1 / 1000
  γ := 2 / 100
  ρ := 1 / 100

/-- Section 5 persistence-regime parameter vector (`ξ = 0.0033`), with `ψ₀ = 2409 / 2100 > 1`. -/
def paperPersistenceParams : SIRParams where
  θ := 73 / 10000
  ξ := 33 / 10000
  η := 1 / 1000
  γ := 2 / 100
  ρ := 1 / 100

/-- Deterministic disease-free elimination parameter vector (`θ = 0.006`), with `ψ₀ = 6 / 7 < 1`. -/
def paperEliminationParams : SIRParams where
  θ := 6 / 1000
  ξ := 3 / 1000
  η := 1 / 1000
  γ := 2 / 100
  ρ := 1 / 100

@[simp] theorem paperExtinctionParams_θ : paperExtinctionParams.θ = 73 / 10000 := rfl
@[simp] theorem paperExtinctionParams_ξ : paperExtinctionParams.ξ = 3 / 1000 := rfl
@[simp] theorem paperExtinctionParams_η : paperExtinctionParams.η = 1 / 1000 := rfl
@[simp] theorem paperExtinctionParams_γ : paperExtinctionParams.γ = 2 / 100 := rfl
@[simp] theorem paperExtinctionParams_ρ : paperExtinctionParams.ρ = 1 / 100 := rfl

@[simp] theorem paperPersistenceParams_θ : paperPersistenceParams.θ = 73 / 10000 := rfl
@[simp] theorem paperPersistenceParams_ξ : paperPersistenceParams.ξ = 33 / 10000 := rfl
@[simp] theorem paperPersistenceParams_η : paperPersistenceParams.η = 1 / 1000 := rfl
@[simp] theorem paperPersistenceParams_γ : paperPersistenceParams.γ = 2 / 100 := rfl
@[simp] theorem paperPersistenceParams_ρ : paperPersistenceParams.ρ = 1 / 100 := rfl

@[simp] theorem paperEliminationParams_θ : paperEliminationParams.θ = 6 / 1000 := rfl
@[simp] theorem paperEliminationParams_ξ : paperEliminationParams.ξ = 3 / 1000 := rfl
@[simp] theorem paperEliminationParams_η : paperEliminationParams.η = 1 / 1000 := rfl
@[simp] theorem paperEliminationParams_γ : paperEliminationParams.γ = 2 / 100 := rfl
@[simp] theorem paperEliminationParams_ρ : paperEliminationParams.ρ = 1 / 100 := rfl

theorem paperExtinctionParams_isPos : paperExtinctionParams.IsPos := by
  rw [SIRParams.isPos_iff]; norm_num

theorem paperPersistenceParams_isPos : paperPersistenceParams.IsPos := by
  rw [SIRParams.isPos_iff]; norm_num

theorem paperEliminationParams_isPos : paperEliminationParams.IsPos := by
  rw [SIRParams.isPos_iff]; norm_num

theorem paperExtinctionParams_basicRepro :
    paperExtinctionParams.basicRepro = 73 / 70 := by
  rw [SIRParams.basicRepro_def]; norm_num

theorem paperPersistenceParams_basicRepro :
    paperPersistenceParams.basicRepro = 2409 / 2100 := by
  rw [SIRParams.basicRepro_def]; norm_num

theorem paperEliminationParams_basicRepro :
    paperEliminationParams.basicRepro = 6 / 7 := by
  rw [SIRParams.basicRepro_def]; norm_num

end Papers.arxiv_2112_14876
