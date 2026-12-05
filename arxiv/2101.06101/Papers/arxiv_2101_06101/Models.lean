module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, "On the relation of
   the COVID-19 reproduction number to the explosive timescales: the case of Italy",
   arXiv:2101.06101 (v1), https://arxiv.org/abs/2101.06101. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Compartmental Epidemiological ODE Models (`arXiv:2101.06101v1`)

Defines the four compartmental ordinary differential equation vector fields studied in
Section 2.1 (`ss:models`) and Appendix A (`app:Rt`) of Patsatzis (`arXiv:2101.06101v1`):
SIRD, SEIRD, SEInsRD, and SIDARTHE, together with their disease-free equilibria (DFEs) and
total population conservation laws.

## Main declarations

* `Papers.«arxiv-2101.06101».SIRDParams`, `sirdField`, `sirdDFE`: 4-compartment SIRD model.
* `Papers.«arxiv-2101.06101».SEIRDParams`, `seirdField`, `seirdDFE`: 5-compartment SEIRD model.
* `Papers.«arxiv-2101.06101».SEInsRDParams`, `seinsrdField`, `seinsrdDFE`: 6-compartment SEInsRD
  model separating normal (`IN`) and severe (`IS`) infections.
* `Papers.«arxiv-2101.06101».SIDARTHEParams`, `sidartheField`, `sidartheDFE`: 8-compartment
  SIDARTHE model.

## Source correspondence

* Section 2.1 (`ss:models`), Eqs. `eq:VF`, `eq:SIRD`, `eq:SEIRD`, `eq:SEInsRD`, and Appendix A
  (`app:Rt`), Eq. `eq:SIDARTHE1` in `elsarticle-template.tex`.

## Formalization notes

* In Eq. `eq:SIDARTHE1` (line 447 of `elsarticle-template.tex`), the first component of the
  SIDARTHE vector field is written `-S(\alpha I - \beta D - \gamma A - \delta R)`, whereas the
  second component and the loss vector `V^-` (line 453) have `+` on all four terms; we use the
  mass-conserving sign `S(\alpha I + \beta D + \gamma A + \delta R)`.
-/

@[expose] public section

namespace Papers.arxiv_2101_06101

/-! ### SIRD model -/

/-- Rate parameters of the four-compartment SIRD model (`eq:SIRD`):
transmission rate `β`, recovery rate `γ`, and disease-induced fatality rate `μ`. -/
@[ext]
structure SIRDParams where
  /-- Transmission rate `β`. -/
  β : ℝ
  /-- Recovery rate `γ`. -/
  γ : ℝ
  /-- Fatality rate `μ`. -/
  μ : ℝ

/-- Positivity condition for SIRD parameters (`β > 0`, `γ ≥ 0`, `μ ≥ 0`, `γ + μ > 0`). -/
def SIRDParams.IsPositive (p : SIRDParams) : Prop :=
  0 < p.β ∧ 0 ≤ p.γ ∧ 0 ≤ p.μ ∧ 0 < p.γ + p.μ

/-- Definitional characterization of `SIRDParams.IsPositive`. -/
theorem SIRDParams.IsPositive_def (p : SIRDParams) :
    p.IsPositive ↔ 0 < p.β ∧ 0 ≤ p.γ ∧ 0 ≤ p.μ ∧ 0 < p.γ + p.μ := Iff.rfl

/-- Vector field `g(y)` of the SIRD ODE system (`eq:SIRD`) on `(S, I, R, D) : Fin 4 → ℝ`. -/
def sirdField (p : SIRDParams) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-p.β * y 0 * y 1,
    p.β * y 0 * y 1 - (p.γ + p.μ) * y 1,
    p.γ * y 1,
    p.μ * y 1]

@[simp]
theorem sirdField_zero (p : SIRDParams) (y : Fin 4 → ℝ) :
    sirdField p y 0 = -p.β * y 0 * y 1 := rfl

@[simp]
theorem sirdField_one (p : SIRDParams) (y : Fin 4 → ℝ) :
    sirdField p y 1 = p.β * y 0 * y 1 - (p.γ + p.μ) * y 1 := rfl

@[simp]
theorem sirdField_two (p : SIRDParams) (y : Fin 4 → ℝ) :
    sirdField p y 2 = p.γ * y 1 := rfl

@[simp]
theorem sirdField_three (p : SIRDParams) (y : Fin 4 → ℝ) :
    sirdField p y 3 = p.μ * y 1 := rfl

/-- Disease-free equilibrium `(S₀, 0, 0, 0)` of the SIRD model (`eq:SIRD2`). -/
def sirdDFE (S₀ : ℝ) : Fin 4 → ℝ := ![S₀, 0, 0, 0]

@[simp]
theorem sirdDFE_apply (S₀ : ℝ) : sirdDFE S₀ = ![S₀, 0, 0, 0] := rfl

/-- Total population fraction `S + I + R + D` is conserved by the SIRD vector field. -/
theorem sirdField_sum (p : SIRDParams) (y : Fin 4 → ℝ) :
    ∑ i : Fin 4, sirdField p y i = 0 := by
  simp [Fin.sum_univ_four, sirdField]
  ring

/-- Every disease-free state `(S₀, 0, 0, 0)` is an equilibrium of the SIRD vector field. -/
theorem sirdField_dfe (p : SIRDParams) (S₀ : ℝ) :
    sirdField p (sirdDFE S₀) = 0 := by
  ext i
  fin_cases i <;> simp [sirdField, sirdDFE]

/-! ### SEIRD model -/

/-- Rate parameters of the five-compartment SEIRD model (`eq:SEIRD`):
transmission rate `β`, incubation transition rate `σ`, recovery rate `γ`, and fatality rate `μ`. -/
@[ext]
structure SEIRDParams where
  /-- Transmission rate `β`. -/
  β : ℝ
  /-- Incubation-to-infectious transition rate `σ`. -/
  σ : ℝ
  /-- Recovery rate `γ`. -/
  γ : ℝ
  /-- Fatality rate `μ`. -/
  μ : ℝ

/-- Positivity condition for SEIRD parameters (`β > 0`, `σ > 0`, `γ ≥ 0`, `μ ≥ 0`, `γ + μ > 0`). -/
def SEIRDParams.IsPositive (p : SEIRDParams) : Prop :=
  0 < p.β ∧ 0 < p.σ ∧ 0 ≤ p.γ ∧ 0 ≤ p.μ ∧ 0 < p.γ + p.μ

/-- Vector field `g(y)` of the SEIRD ODE system (`eq:SEIRD`) on `(S, E, I, R, D) : Fin 5 → ℝ`. -/
def seirdField (p : SEIRDParams) (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-p.β * y 0 * y 2,
    p.β * y 0 * y 2 - p.σ * y 1,
    p.σ * y 1 - (p.γ + p.μ) * y 2,
    p.γ * y 2,
    p.μ * y 2]

@[simp]
theorem seirdField_zero (p : SEIRDParams) (y : Fin 5 → ℝ) :
    seirdField p y 0 = -p.β * y 0 * y 2 := rfl

@[simp]
theorem seirdField_one (p : SEIRDParams) (y : Fin 5 → ℝ) :
    seirdField p y 1 = p.β * y 0 * y 2 - p.σ * y 1 := rfl

@[simp]
theorem seirdField_two (p : SEIRDParams) (y : Fin 5 → ℝ) :
    seirdField p y 2 = p.σ * y 1 - (p.γ + p.μ) * y 2 := rfl

@[simp]
theorem seirdField_three (p : SEIRDParams) (y : Fin 5 → ℝ) :
    seirdField p y 3 = p.γ * y 2 := rfl

@[simp]
theorem seirdField_four (p : SEIRDParams) (y : Fin 5 → ℝ) :
    seirdField p y 4 = p.μ * y 2 := rfl

/-- Disease-free equilibrium `(S₀, 0, 0, 0, 0)` of the SEIRD model (`eq:SEIRD2`). -/
def seirdDFE (S₀ : ℝ) : Fin 5 → ℝ := ![S₀, 0, 0, 0, 0]

@[simp]
theorem seirdDFE_apply (S₀ : ℝ) : seirdDFE S₀ = ![S₀, 0, 0, 0, 0] := rfl

/-- Total population fraction `S + E + I + R + D` is conserved by the SEIRD vector field. -/
theorem seirdField_sum (p : SEIRDParams) (y : Fin 5 → ℝ) :
    ∑ i : Fin 5, seirdField p y i = 0 := by
  simp [Fin.sum_univ_five, seirdField]
  ring

/-- Every disease-free state `(S₀, 0, 0, 0, 0)` is an equilibrium of the SEIRD vector field. -/
theorem seirdField_dfe (p : SEIRDParams) (S₀ : ℝ) :
    seirdField p (seirdDFE S₀) = 0 := by
  ext i
  fin_cases i <;> simp [seirdField, seirdDFE]

/-! ### SEInsRD model -/

/-- Rate parameters of the six-compartment SEInsRD model (`eq:SEInsRD`) distinguishing normally
infected (`IN`) and severely infected (`IS`) compartments. -/
@[ext]
structure SEInsRDParams where
  /-- Transmission rate `β_N` for normally infected individuals. -/
  βN : ℝ
  /-- Transmission rate `β_S` for severely infected individuals. -/
  βS : ℝ
  /-- Incubation transition rate `σ`. -/
  σ : ℝ
  /-- Recovery rate `γ`. -/
  γ : ℝ
  /-- Fatality rate `μ_N` for normally infected individuals. -/
  μN : ℝ
  /-- Fatality rate `μ_S` for severely infected individuals. -/
  μS : ℝ
  /-- Severe-infection branching fraction `ss ∈ [0, 1]`. -/
  ss : ℝ
  /-- Physiological death rate `μ_{TP}`. -/
  μTP : ℝ

/-- Positivity condition for SEInsRD parameters. -/
def SEInsRDParams.IsPositive (p : SEInsRDParams) : Prop :=
  0 < p.βN ∧ 0 < p.βS ∧ 0 < p.σ ∧ 0 ≤ p.γ ∧ 0 ≤ p.μN ∧ 0 ≤ p.μS ∧
    0 < p.γ + p.μN ∧ 0 < p.γ + p.μS ∧ 0 ≤ p.ss ∧ p.ss ≤ 1 ∧ 0 ≤ p.μTP

/-- Vector field `g(y)` of the SEInsRD ODE system (`eq:SEInsRD`) on
`(S, E, IN, IS, R, D) : Fin 6 → ℝ`. -/
def seinsrdField (p : SEInsRDParams) (y : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-p.βN * y 0 * y 2 - p.βS * y 0 * y 3 - p.μTP * y 0,
    p.βN * y 0 * y 2 + p.βS * y 0 * y 3 - p.σ * y 1 - p.μTP * y 1,
    (1 - p.ss) * p.σ * y 1 - p.γ * y 2 - p.μN * y 2,
    p.ss * p.σ * y 1 - p.γ * y 3 - p.μS * y 3,
    p.γ * (y 2 + y 3) - p.μTP * y 4,
    p.μN * y 2 + p.μS * y 3]

@[simp]
theorem seinsrdField_zero (p : SEInsRDParams) (y : Fin 6 → ℝ) :
    seinsrdField p y 0 = -p.βN * y 0 * y 2 - p.βS * y 0 * y 3 - p.μTP * y 0 := rfl

@[simp]
theorem seinsrdField_one (p : SEInsRDParams) (y : Fin 6 → ℝ) :
    seinsrdField p y 1 = p.βN * y 0 * y 2 + p.βS * y 0 * y 3 - p.σ * y 1 - p.μTP * y 1 := rfl

@[simp]
theorem seinsrdField_two (p : SEInsRDParams) (y : Fin 6 → ℝ) :
    seinsrdField p y 2 = (1 - p.ss) * p.σ * y 1 - p.γ * y 2 - p.μN * y 2 := rfl

@[simp]
theorem seinsrdField_three (p : SEInsRDParams) (y : Fin 6 → ℝ) :
    seinsrdField p y 3 = p.ss * p.σ * y 1 - p.γ * y 3 - p.μS * y 3 := rfl

@[simp]
theorem seinsrdField_four (p : SEInsRDParams) (y : Fin 6 → ℝ) :
    seinsrdField p y 4 = p.γ * (y 2 + y 3) - p.μTP * y 4 := rfl

@[simp]
theorem seinsrdField_five (p : SEInsRDParams) (y : Fin 6 → ℝ) :
    seinsrdField p y 5 = p.μN * y 2 + p.μS * y 3 := rfl

/-- Disease-free state `(S₀, 0, 0, 0, 0, 0)` of the SEInsRD model (`eq:SEInsRD2`). -/
def seinsrdDFE (S₀ : ℝ) : Fin 6 → ℝ := ![S₀, 0, 0, 0, 0, 0]

@[simp]
theorem seinsrdDFE_apply (S₀ : ℝ) : seinsrdDFE S₀ = ![S₀, 0, 0, 0, 0, 0] := rfl

/-- Sum of all six SEInsRD compartment rates equals `-μ_{TP} (S + E + R)`. -/
theorem seinsrdField_sum (p : SEInsRDParams) (y : Fin 6 → ℝ) :
    ∑ i : Fin 6, seinsrdField p y i = -p.μTP * (y 0 + y 1 + y 4) := by
  simp [Fin.sum_univ_six, seinsrdField]
  ring

/-- When physiological mortality `μ_{TP} = 0`, total population is conserved in SEInsRD. -/
theorem seinsrdField_sum_of_muTP_eq_zero {p : SEInsRDParams} (hμ : p.μTP = 0)
    (y : Fin 6 → ℝ) : ∑ i : Fin 6, seinsrdField p y i = 0 := by
  rw [seinsrdField_sum, hμ]
  ring

/-- At `μ_{TP} = 0`, `(S₀, 0, 0, 0, 0, 0)` is an equilibrium of the SEInsRD vector field. -/
theorem seinsrdField_dfe {p : SEInsRDParams} (hμ : p.μTP = 0) (S₀ : ℝ) :
    seinsrdField p (seinsrdDFE S₀) = 0 := by
  ext i
  fin_cases i <;> simp [seinsrdField, seinsrdDFE, hμ]

/-! ### SIDARTHE model -/

/-- Rate parameters of the eight-compartment SIDARTHE model (`eq:SIDARTHE1`). -/
@[ext]
structure SIDARTHEParams where
  /-- Contagion rate `α` from undetected asymptomatic `I`. -/
  α : ℝ
  /-- Contagion rate `β` from detected asymptomatic `D`. -/
  β : ℝ
  /-- Contagion rate `γ` from undetected symptomatic `A`. -/
  γ : ℝ
  /-- Contagion rate `δ` from detected symptomatic `R`. -/
  δ : ℝ
  /-- Detection rate `ε` for asymptomatic infected `I → D`. -/
  ε : ℝ
  /-- Symptom-onset rate `ζ` for undetected asymptomatic `I → A`. -/
  ζ : ℝ
  /-- Symptom-onset rate `η` for detected asymptomatic `D → R`. -/
  η : ℝ
  /-- Detection rate `θ` for undetected symptomatic `A → R`. -/
  θ : ℝ
  /-- Recovery rate `κ` from undetected symptomatic `A → H`. -/
  κ : ℝ
  /-- Recovery rate `λ` from undetected asymptomatic `I → H`. -/
  lam : ℝ
  /-- Life-threatening progression rate `μ` from `A → T`. -/
  μ : ℝ
  /-- Life-threatening progression rate `ν` from `R → T`. -/
  ν : ℝ
  /-- Recovery rate `ξ` from detected symptomatic `R → H`. -/
  ξ : ℝ
  /-- Recovery rate `ρ` from detected asymptomatic `D → H`. -/
  ρ : ℝ
  /-- Recovery rate `σ` from threatened `T → H`. -/
  σ : ℝ
  /-- Mortality rate `τ` from threatened `T → E`. -/
  τ : ℝ

/-- Outflow rate `r₁ = ε + ζ + λ` from compartment `I` in SIDARTHE (`eq:Rt`). -/
def SIDARTHEParams.r₁ (p : SIDARTHEParams) : ℝ := p.ε + p.ζ + p.lam

/-- Outflow rate `r₂ = η + ρ` from compartment `D` in SIDARTHE (`eq:Rt`). -/
def SIDARTHEParams.r₂ (p : SIDARTHEParams) : ℝ := p.η + p.ρ

/-- Outflow rate `r₃ = κ + μ + θ` from compartment `A` in SIDARTHE (`eq:Rt`). -/
def SIDARTHEParams.r₃ (p : SIDARTHEParams) : ℝ := p.κ + p.μ + p.θ

/-- Outflow rate `r₄ = ν + ξ` from compartment `R` in SIDARTHE (`eq:Rt`). -/
def SIDARTHEParams.r₄ (p : SIDARTHEParams) : ℝ := p.ν + p.ξ

/-- Outflow rate `r₅ = σ + τ` from compartment `T` in SIDARTHE (`eq:SIDARTHE2`). -/
def SIDARTHEParams.r₅ (p : SIDARTHEParams) : ℝ := p.σ + p.τ

/-- Definitional formula for `SIDARTHEParams.r₁`. -/
theorem SIDARTHEParams.r₁_def (p : SIDARTHEParams) : p.r₁ = p.ε + p.ζ + p.lam := rfl

/-- Definitional formula for `SIDARTHEParams.r₂`. -/
theorem SIDARTHEParams.r₂_def (p : SIDARTHEParams) : p.r₂ = p.η + p.ρ := rfl

/-- Definitional formula for `SIDARTHEParams.r₃`. -/
theorem SIDARTHEParams.r₃_def (p : SIDARTHEParams) : p.r₃ = p.κ + p.μ + p.θ := rfl

/-- Definitional formula for `SIDARTHEParams.r₄`. -/
theorem SIDARTHEParams.r₄_def (p : SIDARTHEParams) : p.r₄ = p.ν + p.ξ := rfl

/-- Definitional formula for `SIDARTHEParams.r₅`. -/
theorem SIDARTHEParams.r₅_def (p : SIDARTHEParams) : p.r₅ = p.σ + p.τ := rfl

/-- Positivity condition for SIDARTHE parameters ensuring all outflow rates `r₁, …, r₅ > 0`. -/
def SIDARTHEParams.IsPositive (p : SIDARTHEParams) : Prop :=
  0 ≤ p.α ∧ 0 ≤ p.β ∧ 0 ≤ p.γ ∧ 0 ≤ p.δ ∧
    0 ≤ p.ε ∧ 0 ≤ p.ζ ∧ 0 ≤ p.η ∧ 0 ≤ p.θ ∧
    0 ≤ p.κ ∧ 0 ≤ p.lam ∧ 0 ≤ p.μ ∧ 0 ≤ p.ν ∧
    0 ≤ p.ξ ∧ 0 ≤ p.ρ ∧ 0 ≤ p.σ ∧ 0 ≤ p.τ ∧
    0 < p.r₁ ∧ 0 < p.r₂ ∧ 0 < p.r₃ ∧ 0 < p.r₄ ∧ 0 < p.r₅

/-- Vector field `g(y)` of the SIDARTHE ODE system (`eq:SIDARTHE1`) on
`(S, I, D, A, R, T, H, E) : Fin 8 → ℝ`. -/
def sidartheField (p : SIDARTHEParams) (y : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![-y 0 * (p.α * y 1 + p.β * y 2 + p.γ * y 3 + p.δ * y 4),
    y 0 * (p.α * y 1 + p.β * y 2 + p.γ * y 3 + p.δ * y 4) - p.r₁ * y 1,
    p.ε * y 1 - p.r₂ * y 2,
    p.ζ * y 1 - p.r₃ * y 3,
    p.η * y 2 + p.θ * y 3 - p.r₄ * y 4,
    p.μ * y 3 + p.ν * y 4 - p.r₅ * y 5,
    p.lam * y 1 + p.ρ * y 2 + p.κ * y 3 + p.ξ * y 4 + p.σ * y 5,
    p.τ * y 5]

@[simp]
theorem sidartheField_zero (p : SIDARTHEParams) (y : Fin 8 → ℝ) :
    sidartheField p y 0 = -y 0 * (p.α * y 1 + p.β * y 2 + p.γ * y 3 + p.δ * y 4) := rfl

@[simp]
theorem sidartheField_one (p : SIDARTHEParams) (y : Fin 8 → ℝ) :
    sidartheField p y 1 =
      y 0 * (p.α * y 1 + p.β * y 2 + p.γ * y 3 + p.δ * y 4) - p.r₁ * y 1 := rfl

@[simp]
theorem sidartheField_two (p : SIDARTHEParams) (y : Fin 8 → ℝ) :
    sidartheField p y 2 = p.ε * y 1 - p.r₂ * y 2 := rfl

@[simp]
theorem sidartheField_three (p : SIDARTHEParams) (y : Fin 8 → ℝ) :
    sidartheField p y 3 = p.ζ * y 1 - p.r₃ * y 3 := rfl

@[simp]
theorem sidartheField_four (p : SIDARTHEParams) (y : Fin 8 → ℝ) :
    sidartheField p y 4 = p.η * y 2 + p.θ * y 3 - p.r₄ * y 4 := rfl

@[simp]
theorem sidartheField_five (p : SIDARTHEParams) (y : Fin 8 → ℝ) :
    sidartheField p y 5 = p.μ * y 3 + p.ν * y 4 - p.r₅ * y 5 := rfl

@[simp]
theorem sidartheField_six (p : SIDARTHEParams) (y : Fin 8 → ℝ) :
    sidartheField p y 6 = p.lam * y 1 + p.ρ * y 2 + p.κ * y 3 + p.ξ * y 4 + p.σ * y 5 := rfl

@[simp]
theorem sidartheField_seven (p : SIDARTHEParams) (y : Fin 8 → ℝ) :
    sidartheField p y 7 = p.τ * y 5 := rfl

/-- Disease-free equilibrium `(S₀, 0, 0, 0, 0, 0, 0, 0)` of SIDARTHE (`eq:SIDARTHE2`). -/
def sidartheDFE (S₀ : ℝ) : Fin 8 → ℝ := ![S₀, 0, 0, 0, 0, 0, 0, 0]

@[simp]
theorem sidartheDFE_apply (S₀ : ℝ) : sidartheDFE S₀ = ![S₀, 0, 0, 0, 0, 0, 0, 0] := rfl

/-- Total population fraction `S + I + D + A + R + T + H + E` is conserved by SIDARTHE. -/
theorem sidartheField_sum (p : SIDARTHEParams) (y : Fin 8 → ℝ) :
    ∑ i : Fin 8, sidartheField p y i = 0 := by
  simp [Fin.sum_univ_eight, sidartheField, SIDARTHEParams.r₁, SIDARTHEParams.r₂,
    SIDARTHEParams.r₃, SIDARTHEParams.r₄, SIDARTHEParams.r₅]
  ring

/-- Every disease-free state `(S₀, 0, …, 0)` is an equilibrium of the SIDARTHE vector field. -/
theorem sidartheField_dfe (p : SIDARTHEParams) (S₀ : ℝ) :
    sidartheField p (sidartheDFE S₀) = 0 := by
  ext i
  fin_cases i <;> simp [sidartheField, sidartheDFE]

end Papers.arxiv_2101_06101
