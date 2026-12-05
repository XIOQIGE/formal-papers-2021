module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cristiane M. Batistela, Diego P. F. Correa,
Átila M Bueno, and José R. C. Piqueira, "SIRSi-Vaccine dynamical model for Covid-19 pandemic",
arXiv:2104.07402 (v1), https://arxiv.org/abs/2104.07402. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07402.Models
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# SIRSi-Vaccine Equilibria, Vaccination Threshold, and Jacobian (`arXiv:2104.07402v1`, Section 3.2)

This module formalizes the equilibrium analysis, critical vaccination threshold, simplex
feasibility characterizations, and exact Fréchet-derivative Jacobian of the reduced
three-compartment SIRSi-Vaccine model (`Papers.arxiv_2104_07402.sirsiVaccineReducedField`) from
Section 3.2 (``) of Cristiane M. Batistela, Diego P. F. Correa,
Átila M Bueno, and José R. C. Piqueira, *SIRSi-Vaccine dynamical model for Covid-19 pandemic*
(`arXiv:2104.07402v1`):

1. **Disease-free and endemic equilibria and critical vaccination threshold**:
   the disease-free equilibrium $P_{df2}$ (`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree`),
   the endemic factor $\psi$ (`Papers.arxiv_2104_07402.sirsiVaccinePsi`), the endemic equilibrium
   $P_{e2}$ (`Papers.arxiv_2104_07402.sirsiVaccineEndemic`), the critical vaccination rate
   threshold $(R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`),
   exhaustive classification of equilibria of
   `Papers.arxiv_2104_07402.sirsiVaccineReducedField`, recovered-fraction identities, simplex
   feasibility characterizations, simplex infeasibility and negative-$\omega$ necessity when
   $R_0 < 1$, and coincidence of $P_{e2}$ with $P_{df2}$ at $\omega = (R_0 - 1)(\mu + \gamma)$.
2. **Jacobian matrix as genuine Fréchet derivative**:
   the $3 \times 3$ Jacobian matrix `Papers.arxiv_2104_07402.sirsiVaccineJacobian` and proof that
   `Matrix.toEuclideanCLM (Papers.arxiv_2104_07402.sirsiVaccineJacobian ... x)` is the Fréchet
   derivative of `Papers.arxiv_2104_07402.sirsiVaccineReducedField` at every $x \in \mathbb{R}^3$.

## Main declarations

- **Equilibria, vaccination threshold & simplex feasibility**:
  `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree`,
  `Papers.arxiv_2104_07402.sirsiVaccinePsi`,
  `Papers.arxiv_2104_07402.sirsiVaccineEndemic`,
  `Papers.arxiv_2104_07402.sirsiVaccineThreshold`,
  `Papers.arxiv_2104_07402.sirsiVaccineThreshold_eq`,
  `Papers.arxiv_2104_07402.sirsiVaccineReducedField_sirsiVaccineDiseaseFree`,
  `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree_susceptible_pos`,
  `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree_mem_sirsiReducedSimplex`,
  `Papers.arxiv_2104_07402.sirsiRecoveredCoord_sirsiVaccineDiseaseFree`,
  `Papers.arxiv_2104_07402.sirsiVaccineReducedField_sirsiVaccineEndemic`,
  `Papers.arxiv_2104_07402.sirsiVaccineReducedField_eq_zero_iff_of_ne_zero`,
  `Papers.arxiv_2104_07402.sirsiVaccineReducedField_eq_zero_iff`,
  `Papers.arxiv_2104_07402.sirsiRecoveredCoord_sirsiVaccineEndemic`,
  `Papers.arxiv_2104_07402.sirsiVaccinePsi_nonneg_iff`,
  `Papers.arxiv_2104_07402.sirsiVaccinePsi_pos_iff`,
  `Papers.arxiv_2104_07402.le_sirsiVaccineThreshold_of_sirsiVaccineEndemic_mem`,
  `Papers.arxiv_2104_07402.neg_of_le_sirsiVaccineThreshold_of_R0_lt_one`,
  `Papers.arxiv_2104_07402.neg_of_sirsiVaccineEndemic_mem_of_R0_lt_one`,
  `Papers.arxiv_2104_07402.sirsiVaccineEndemic_notMem_sirsiReducedSimplex_of_R0_lt_one`,
  `Papers.arxiv_2104_07402.sirsiVaccineEndemic_mem_sirsiReducedSimplex_iff`,
  `Papers.arxiv_2104_07402.sirsiVaccineEndemic_mem_sirsiReducedSimplex_and_pos_iff`,
  `Papers.arxiv_2104_07402.sirsiVaccineEndemic_eq_sirsiVaccineDiseaseFree_iff`,
  `Papers.arxiv_2104_07402.sirsiVaccineReducedField_eq_zero_and_mem_iff_of_gt`.
- **Jacobian matrix & Fréchet derivative**:
  `Papers.arxiv_2104_07402.sirsiVaccineJacobian`,
  `Papers.arxiv_2104_07402.hasFDerivAt_sirsiVaccineReducedField`,
  `Papers.arxiv_2104_07402.fderiv_sirsiVaccineReducedField`.

## Source correspondence

- Section 3.2 (``, `arXiv:2104.07402v1` lines 647–772):
  - ``:
    `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree`,
    `Papers.arxiv_2104_07402.sirsiVaccineReducedField_sirsiVaccineDiseaseFree`,
    `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree_mem_sirsiReducedSimplex`,
    `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree_susceptible_pos`,
    `Papers.arxiv_2104_07402.sirsiRecoveredCoord_sirsiVaccineDiseaseFree`.
  - ``, ``:
    `Papers.arxiv_2104_07402.sirsiVaccinePsi`,
    `Papers.arxiv_2104_07402.sirsiVaccineEndemic`,
    `Papers.arxiv_2104_07402.sirsiVaccineReducedField_sirsiVaccineEndemic`,
    `Papers.arxiv_2104_07402.sirsiVaccineReducedField_eq_zero_iff_of_ne_zero`,
    `Papers.arxiv_2104_07402.sirsiVaccineReducedField_eq_zero_iff`,
    `Papers.arxiv_2104_07402.sirsiRecoveredCoord_sirsiVaccineEndemic`.
  - ``:
    `Papers.arxiv_2104_07402.sirsiVaccineJacobian`,
    `Papers.arxiv_2104_07402.hasFDerivAt_sirsiVaccineReducedField`,
    `Papers.arxiv_2104_07402.fderiv_sirsiVaccineReducedField`.
  - `` and ``
    (lines 739–761):
    `Papers.arxiv_2104_07402.sirsiVaccineThreshold`,
    `Papers.arxiv_2104_07402.sirsiVaccineThreshold_eq`,
    `Papers.arxiv_2104_07402.sirsiVaccinePsi_nonneg_iff`,
    `Papers.arxiv_2104_07402.sirsiVaccinePsi_pos_iff`,
    `Papers.arxiv_2104_07402.le_sirsiVaccineThreshold_of_sirsiVaccineEndemic_mem`,
    `Papers.arxiv_2104_07402.neg_of_le_sirsiVaccineThreshold_of_R0_lt_one`,
    `Papers.arxiv_2104_07402.neg_of_sirsiVaccineEndemic_mem_of_R0_lt_one`,
    `Papers.arxiv_2104_07402.sirsiVaccineEndemic_notMem_sirsiReducedSimplex_of_R0_lt_one`,
    `Papers.arxiv_2104_07402.sirsiVaccineEndemic_mem_sirsiReducedSimplex_iff`,
    `Papers.arxiv_2104_07402.sirsiVaccineEndemic_mem_sirsiReducedSimplex_and_pos_iff`,
    `Papers.arxiv_2104_07402.sirsiVaccineEndemic_eq_sirsiVaccineDiseaseFree_iff`,
    `Papers.arxiv_2104_07402.sirsiVaccineReducedField_eq_zero_and_mem_iff_of_gt`.

## Formalization notes

- At boundary equality $\omega = (R_0 - 1)(\mu + \gamma)$ in
  `` ($\omega \le (R_0 - 1)(\mu + \gamma)$, vs. Section 6
  lines 1160–1161 stating that the endemic equilibrium existence condition implies instability of
  the disease-free equilibrium), $P_{e2}$ coalesces with $P_{df2}$
  (`Papers.arxiv_2104_07402.sirsiVaccineEndemic_eq_sirsiVaccineDiseaseFree_iff`).
-/

public section

namespace Papers.arxiv_2104_07402

open ODE Filter Function Matrix Metric Polynomial Set Topology

/-! ## 1. Disease-Free Equilibrium, Endemic Equilibrium, and Vaccination Threshold -/

section EquilibriaAndThreshold

/-- Disease-free equilibrium
$P_{df2} = \bigl(\frac{\mu + \gamma}{\mu + \gamma + \omega}, 0, 0\bigr)$ of the reduced
three-compartment SIRSi-Vaccine model (`Papers.arxiv_2104_07402.sirsiVaccineReducedField`). -/
noncomputable def sirsiVaccineDiseaseFree (μ γ ω : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(μ + γ) / (μ + γ + ω), 0, 0]

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree`. -/
theorem sirsiVaccineDiseaseFree_def (μ γ ω : ℝ) :
    sirsiVaccineDiseaseFree μ γ ω = WithLp.toLp 2 ![(μ + γ) / (μ + γ + ω), 0, 0] := by rfl

@[simp, grind =] theorem sirsiVaccineDiseaseFree_apply_zero (μ γ ω : ℝ) :
    sirsiVaccineDiseaseFree μ γ ω 0 = (μ + γ) / (μ + γ + ω) := by rfl
@[simp, grind =] theorem sirsiVaccineDiseaseFree_apply_one (μ γ ω : ℝ) :
    sirsiVaccineDiseaseFree μ γ ω 1 = 0 := by rfl
@[simp, grind =] theorem sirsiVaccineDiseaseFree_apply_two (μ γ ω : ℝ) :
    sirsiVaccineDiseaseFree μ γ ω 2 = 0 := by rfl

/-- Endemic equilibrium scaling factor
$\psi = \frac{\alpha(1 - \theta)(\gamma + \mu) - (\beta_1 + \beta_2 + \mu)(\gamma + \mu + \omega)}
{\alpha(1 - \theta)((\beta_1 + \beta_2 + \gamma + \mu)(\beta_3 + \mu) + \beta_2 \gamma)}$
for the reduced SIRSi-Vaccine model. -/
noncomputable def sirsiVaccinePsi (μ γ α θ β₁ β₂ β₃ ω : ℝ) : ℝ :=
  (α * (1 - θ) * (γ + μ) - (β₁ + β₂ + μ) * (γ + μ + ω)) /
    (α * (1 - θ) * ((β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ))

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiVaccinePsi`. -/
theorem sirsiVaccinePsi_def (μ γ α θ β₁ β₂ β₃ ω : ℝ) :
    sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω =
      (α * (1 - θ) * (γ + μ) - (β₁ + β₂ + μ) * (γ + μ + ω)) /
        (α * (1 - θ) * ((β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ)) := by rfl

/-- Endemic equilibrium
$P_{e2} = \bigl(\frac{\beta_1 + \beta_2 + \mu}{\alpha(1 - \theta)},
(\beta_3 + \mu)\psi, \beta_2 \psi\bigr)$ of the reduced three-compartment SIRSi-Vaccine model
(`Papers.arxiv_2104_07402.sirsiVaccineReducedField`). -/
noncomputable def sirsiVaccineEndemic (μ γ α θ β₁ β₂ β₃ ω : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(β₁ + β₂ + μ) / (α * (1 - θ)),
      (β₃ + μ) * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω,
      β₂ * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω]

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiVaccineEndemic`. -/
theorem sirsiVaccineEndemic_def (μ γ α θ β₁ β₂ β₃ ω : ℝ) :
    sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω = WithLp.toLp 2
      ![(β₁ + β₂ + μ) / (α * (1 - θ)),
        (β₃ + μ) * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω,
        β₂ * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω] := by rfl

@[simp, grind =] theorem sirsiVaccineEndemic_apply_zero (μ γ α θ β₁ β₂ β₃ ω : ℝ) :
    sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 0 = (β₁ + β₂ + μ) / (α * (1 - θ)) := by rfl
@[simp, grind =] theorem sirsiVaccineEndemic_apply_one (μ γ α θ β₁ β₂ β₃ ω : ℝ) :
    sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 1 =
      (β₃ + μ) * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω := by rfl
@[simp, grind =] theorem sirsiVaccineEndemic_apply_two (μ γ α θ β₁ β₂ β₃ ω : ℝ) :
    sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 2 =
      β₂ * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω := by rfl

/-- Critical vaccination rate threshold $(R_0 - 1)(\mu + \gamma)$ separating disease-free stability
from endemic equilibrium feasibility in the SIRSi-Vaccine model. -/
noncomputable def sirsiVaccineThreshold (μ γ α θ β₁ β₂ : ℝ) : ℝ :=
  (sirsiBasicReproductionNumber μ α θ β₁ β₂ - 1) * (μ + γ)

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiVaccineThreshold`. -/
theorem sirsiVaccineThreshold_def (μ γ α θ β₁ β₂ : ℝ) :
    sirsiVaccineThreshold μ γ α θ β₁ β₂ =
      (sirsiBasicReproductionNumber μ α θ β₁ β₂ - 1) * (μ + γ) := by rfl

/-- Explicit expansion of `Papers.arxiv_2104_07402.sirsiVaccineThreshold` in terms of the model
rates $\bigl(\frac{\alpha(1 - \theta)}{\beta_1 + \beta_2 + \mu} - 1\bigr)(\mu + \gamma)$. -/
theorem sirsiVaccineThreshold_eq (μ γ α θ β₁ β₂ : ℝ) :
    sirsiVaccineThreshold μ γ α θ β₁ β₂ =
      (α * (1 - θ) / (β₁ + β₂ + μ) - 1) * (μ + γ) := by
  rw [sirsiVaccineThreshold_def, sirsiBasicReproductionNumber_def]

private lemma sirsiVaccinePsi_num_eq_mul_sub {μ γ : ℝ} (α θ : ℝ) {β₁ β₂ : ℝ} (ω : ℝ)
    (hβ : β₁ + β₂ + μ ≠ 0) :
    α * (1 - θ) * (γ + μ) - (β₁ + β₂ + μ) * (γ + μ + ω) =
      (β₁ + β₂ + μ) * (sirsiVaccineThreshold μ γ α θ β₁ β₂ - ω) := by
  rw [sirsiVaccineThreshold_eq]
  field_simp
  ring

private lemma sirsiVaccinePsi_denom_pos {μ γ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    0 < (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ :=
  add_pos_of_pos_of_nonneg
    (mul_pos (add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg hβ₁ hβ₂) hγ) hμ)
      (add_pos_of_nonneg_of_pos hβ₃ hμ))
    (mul_nonneg hβ₂ hγ)

/-- Whenever $\mu + \gamma + \omega \ne 0$, the disease-free state
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is an equilibrium of
`Papers.arxiv_2104_07402.sirsiVaccineReducedField`. -/
theorem sirsiVaccineReducedField_sirsiVaccineDiseaseFree {μ γ : ℝ} (α θ β₁ β₂ β₃ : ℝ) {ω : ℝ}
    (hμγω : μ + γ + ω ≠ 0) :
    sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω (sirsiVaccineDiseaseFree μ γ ω) = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sirsiVaccineReducedField_apply_zero,
      sirsiVaccineDiseaseFree_apply_zero, sirsiVaccineDiseaseFree_apply_one,
      sirsiVaccineDiseaseFree_apply_two, PiLp.zero_apply]
    field_simp [hμγω]
    ring
  · simp
  · simp

/-- For $0 < \mu + \gamma$ and $0 \le \omega$, the susceptible fraction $s^\ast$ at
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is strictly positive. -/
theorem sirsiVaccineDiseaseFree_susceptible_pos {μ γ ω : ℝ} (hμγ : 0 < μ + γ) (hω : 0 ≤ ω) :
    0 < sirsiVaccineDiseaseFree μ γ ω 0 := by
  rw [sirsiVaccineDiseaseFree_apply_zero]
  exact div_pos hμγ (add_pos_of_pos_of_nonneg hμγ hω)

/-- For $0 < \mu + \gamma$ and $0 \le \omega$, the disease-free equilibrium
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` belongs to
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem sirsiVaccineDiseaseFree_mem_sirsiReducedSimplex {μ γ ω : ℝ}
    (hμγ : 0 < μ + γ) (hω : 0 ≤ ω) :
    sirsiVaccineDiseaseFree μ γ ω ∈ sirsiReducedSimplex := by
  have hden : 0 < μ + γ + ω := add_pos_of_pos_of_nonneg hμγ hω
  rw [mem_sirsiReducedSimplex_iff]
  simp only [sirsiVaccineDiseaseFree_apply_zero, sirsiVaccineDiseaseFree_apply_one,
    sirsiVaccineDiseaseFree_apply_two, add_zero]
  exact ⟨(div_pos hμγ hden).le, le_rfl, le_rfl, (div_le_one hden).mpr (le_add_of_nonneg_right hω)⟩

/-- Recovered fraction $r^\ast = \frac{\omega}{\mu + \gamma + \omega}$ at the disease-free
equilibrium `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` when $\mu + \gamma + \omega \ne
0$. -/
theorem sirsiRecoveredCoord_sirsiVaccineDiseaseFree {μ γ ω : ℝ} (hμγω : μ + γ + ω ≠ 0) :
    sirsiRecoveredCoord (sirsiVaccineDiseaseFree μ γ ω) = ω / (μ + γ + ω) := by
  simp only [sirsiRecoveredCoord_apply, sirsiVaccineDiseaseFree_apply_zero,
    sirsiVaccineDiseaseFree_apply_one, sirsiVaccineDiseaseFree_apply_two, sub_zero]
  field_simp [hμγω]
  ring

/-- Whenever $\alpha(1 - \theta) \ne 0$ and
$(\beta_1 + \beta_2 + \gamma + \mu)(\beta_3 + \mu) + \beta_2 \gamma \ne 0$, the endemic point
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` is an equilibrium of
`Papers.arxiv_2104_07402.sirsiVaccineReducedField`. -/
theorem sirsiVaccineReducedField_sirsiVaccineEndemic {μ γ α θ β₁ β₂ β₃ : ℝ} (ω : ℝ)
    (hαθ : α * (1 - θ) ≠ 0)
    (hD : (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ ≠ 0) :
    sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω
      (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) = 0 := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sirsiVaccineReducedField_apply_zero,
      sirsiVaccineEndemic_apply_zero, sirsiVaccineEndemic_apply_one,
      sirsiVaccineEndemic_apply_two, sirsiVaccinePsi_def, PiLp.zero_apply]
    set a := α * (1 - θ)
    set D := (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ
    have haD : a * D ≠ 0 := mul_ne_zero hαθ hD
    field_simp
    ring
  · simp only [Fin.mk_one, Fin.isValue, sirsiVaccineReducedField_apply_one,
      sirsiVaccineEndemic_apply_zero, sirsiVaccineEndemic_apply_one, PiLp.zero_apply,
      mul_div_cancel₀ _ hαθ, sub_self]
  · simp only [Fin.reduceFinMk, Fin.isValue, sirsiVaccineReducedField_apply_two,
      sirsiVaccineEndemic_apply_one, sirsiVaccineEndemic_apply_two, PiLp.zero_apply]
    ring

/-- **Algebraic equilibrium classification for
`Papers.arxiv_2104_07402.sirsiVaccineReducedField`**: under the exact nonvanishing denominator
conditions $\mu + \gamma + \omega \ne 0$, $\alpha(1 - \theta) \ne 0$, $\beta_3 + \mu \ne 0$, and
$(\beta_1 + \beta_2 + \gamma + \mu)(\beta_3 + \mu) + \beta_2 \gamma \ne 0$, a vector
$x \in \mathbb{R}^3$ is an equilibrium of `Papers.arxiv_2104_07402.sirsiVaccineReducedField` if
and only if $x = P_{df2}$ or $x = P_{e2}$. -/
theorem sirsiVaccineReducedField_eq_zero_iff_of_ne_zero {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμγω : μ + γ + ω ≠ 0) (hαθ : α * (1 - θ) ≠ 0) (hβ₃μ : β₃ + μ ≠ 0)
    (hD : (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x = 0 ↔
      x = sirsiVaccineDiseaseFree μ γ ω ∨ x = sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω := by
  constructor
  · intro hx
    have h0 : sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x 0 = 0 := by rw [hx]; rfl
    have h1 : sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x 1 = 0 := by rw [hx]; rfl
    have h2 : sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x 2 = 0 := by rw [hx]; rfl
    simp only [sirsiVaccineReducedField_apply_zero, sirsiVaccineReducedField_apply_one,
      sirsiVaccineReducedField_apply_two] at h0 h1 h2
    have h1_fac : (α * (1 - θ) * x 0 - (β₁ + β₂ + μ)) * x 1 = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h1_fac with hs | hi0
    · right
      have hx0 : x 0 = (β₁ + β₂ + μ) / (α * (1 - θ)) := by
        rw [eq_div_iff hαθ]; linear_combination hs
      have hx2_rel : (β₃ + μ) * x 2 = β₂ * x 1 := by linear_combination -h2
      have hax0 : α * (1 - θ) * x 0 = β₁ + β₂ + μ := by linear_combination hs
      have hpsi_rel :
          ((β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ) * x 1 =
            (β₃ + μ) * (μ + γ - (μ + γ + ω) * x 0) := by
        calc ((β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ) * x 1
            = (β₃ + μ) * ((α * (1 - θ) * x 0 + γ) * x 1) + γ * ((β₃ + μ) * x 2) := by
                rw [hax0, hx2_rel]; ring
          _ = (β₃ + μ) * (μ + γ - (μ + γ + ω) * x 0) := by linear_combination -(β₃ + μ) * h0
      have hx1 : x 1 = (β₃ + μ) * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω := by
        rw [hx0] at hpsi_rel
        rw [sirsiVaccinePsi_def]
        set a := α * (1 - θ)
        set D := (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ
        have haD : a * D ≠ 0 := mul_ne_zero hαθ hD
        apply mul_left_cancel₀ hD
        rw [hpsi_rel]
        field_simp
        ring
      have hx2 : x 2 = β₂ * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω := by
        apply mul_left_cancel₀ hβ₃μ
        rw [hx2_rel, hx1]; ring
      ext i
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
    · left
      have hx2 : x 2 = 0 := by
        apply mul_left_cancel₀ hβ₃μ
        rw [hi0] at h2; linear_combination -h2
      have hx0 : x 0 = (μ + γ) / (μ + γ + ω) := by
        rw [eq_div_iff hμγω]
        rw [hi0, hx2] at h0; linear_combination -h0
      ext i
      fin_cases i
      · exact hx0
      · exact hi0
      · exact hx2
  · rintro (rfl | rfl)
    · exact sirsiVaccineReducedField_sirsiVaccineDiseaseFree α θ β₁ β₂ β₃ hμγω
    · exact sirsiVaccineReducedField_sirsiVaccineEndemic ω hαθ hD

/-- **Complete equilibrium classification for
`Papers.arxiv_2104_07402.sirsiVaccineReducedField`** under epidemiological parameter bounds
($0 < \mu$, $0 \le \gamma$, $0 < \alpha$, $\theta < 1$, $0 \le \beta_1$, $0 \le \beta_2$,
$0 \le \beta_3$, $0 \le \omega$): every equilibrium of the reduced SIRSi-Vaccine system equals
either `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` ($P_{df2}$) or
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` ($P_{e2}$). -/
theorem sirsiVaccineReducedField_eq_zero_iff {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x = 0 ↔
      x = sirsiVaccineDiseaseFree μ γ ω ∨ x = sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω :=
  sirsiVaccineReducedField_eq_zero_iff_of_ne_zero
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hμ hγ) hω).ne'
    (mul_pos hα (sub_pos.mpr hθ)).ne'
    (add_pos_of_nonneg_of_pos hβ₃ hμ).ne'
    (sirsiVaccinePsi_denom_pos hμ hγ hβ₁ hβ₂ hβ₃).ne' x

/-- Recovered fraction $r^\ast = \frac{\beta_1 i^\ast + \beta_3 s_{\mathrm{ick}}^\ast + \omega
s^\ast}{\gamma + \mu}$ at the endemic equilibrium
`Papers.arxiv_2104_07402.sirsiVaccineEndemic`. -/
theorem sirsiRecoveredCoord_sirsiVaccineEndemic {μ γ α θ β₁ β₂ β₃ : ℝ} (ω : ℝ)
    (hγμ : γ + μ ≠ 0) (hαθ : α * (1 - θ) ≠ 0)
    (hD : (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ ≠ 0) :
    sirsiRecoveredCoord (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) =
      (β₁ * sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 1 +
        β₃ * sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 2 +
        ω * sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 0) / (γ + μ) := by
  set x := sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω
  have heq := sirsiVaccineReducedField_sirsiVaccineEndemic ω hαθ hD
  have h0 : sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x 0 = 0 := by rw [heq]; rfl
  have h1 : sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x 1 = 0 := by rw [heq]; rfl
  have h2 : sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x 2 = 0 := by rw [heq]; rfl
  simp only [sirsiVaccineReducedField_apply_zero, sirsiVaccineReducedField_apply_one,
    sirsiVaccineReducedField_apply_two] at h0 h1 h2
  rw [sirsiRecoveredCoord_apply, eq_div_iff hγμ]
  linear_combination h0 + h1 + h2

/-- Under $0 < \mu$, $0 \le \gamma$, $0 < \alpha$, $\theta < 1$, $0 \le \beta_1$, $0 \le \beta_2$,
and $0 \le \beta_3$, the endemic factor `Papers.arxiv_2104_07402.sirsiVaccinePsi` is nonnegative
if and only if $\omega \le (R_0 - 1)(\mu + \gamma)$
(`Papers.arxiv_2104_07402.sirsiVaccineThreshold`). -/
theorem sirsiVaccinePsi_nonneg_iff {μ γ α θ β₁ β₂ β₃ : ℝ} (ω : ℝ)
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    0 ≤ sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω ↔ ω ≤ sirsiVaccineThreshold μ γ α θ β₁ β₂ := by
  have hβ : 0 < β₁ + β₂ + μ := add_pos_of_nonneg_of_pos (add_nonneg hβ₁ hβ₂) hμ
  have hden : 0 < α * (1 - θ) * ((β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ) :=
    mul_pos (mul_pos hα (sub_pos.mpr hθ)) (sirsiVaccinePsi_denom_pos hμ hγ hβ₁ hβ₂ hβ₃)
  rw [sirsiVaccinePsi_def, sirsiVaccinePsi_num_eq_mul_sub α θ ω hβ.ne',
    div_nonneg_iff, mul_nonneg_iff_of_pos_left hβ, sub_nonneg]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd hden (not_lt.mpr h2.2)),
    fun h ↦ Or.inl ⟨h, hden.le⟩⟩

/-- Under $0 < \mu$, $0 \le \gamma$, $0 < \alpha$, $\theta < 1$, $0 \le \beta_1$, $0 \le \beta_2$,
and $0 \le \beta_3$, the endemic factor `Papers.arxiv_2104_07402.sirsiVaccinePsi` is strictly
positive if and only if $\omega < (R_0 - 1)(\mu + \gamma)$
(`Papers.arxiv_2104_07402.sirsiVaccineThreshold`). -/
theorem sirsiVaccinePsi_pos_iff {μ γ α θ β₁ β₂ β₃ : ℝ} (ω : ℝ)
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    0 < sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω ↔ ω < sirsiVaccineThreshold μ γ α θ β₁ β₂ := by
  have hβ : 0 < β₁ + β₂ + μ := add_pos_of_nonneg_of_pos (add_nonneg hβ₁ hβ₂) hμ
  have hden : 0 < α * (1 - θ) * ((β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ) :=
    mul_pos (mul_pos hα (sub_pos.mpr hθ)) (sirsiVaccinePsi_denom_pos hμ hγ hβ₁ hβ₂ hβ₃)
  rw [sirsiVaccinePsi_def, sirsiVaccinePsi_num_eq_mul_sub α θ ω hβ.ne',
    div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hβ, sub_pos]

/-- **Necessary condition for endemic equilibrium feasibility** (valid for every real $\omega \in
\mathbb{R}$): if `Papers.arxiv_2104_07402.sirsiVaccineEndemic` belongs to
`Papers.arxiv_2104_07402.sirsiReducedSimplex`, then $\omega \le (R_0 - 1)(\mu + \gamma)$
(`Papers.arxiv_2104_07402.sirsiVaccineThreshold`). -/
theorem le_sirsiVaccineThreshold_of_sirsiVaccineEndemic_mem {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hmem : sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∈ sirsiReducedSimplex) :
    ω ≤ sirsiVaccineThreshold μ γ α θ β₁ β₂ := by
  have h1 : 0 ≤ (β₃ + μ) * sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω :=
    (mem_sirsiReducedSimplex_iff.mp hmem).2.1
  have hβ₃μ : 0 < β₃ + μ := add_pos_of_nonneg_of_pos hβ₃ hμ
  exact (sirsiVaccinePsi_nonneg_iff ω hμ hγ hα hθ hβ₁ hβ₂ hβ₃).mp
    (nonneg_of_mul_nonneg_right h1 hβ₃μ)

/-- When $0 < \mu + \gamma$ and $R_0 < 1$, any real $\omega \le (R_0 - 1)(\mu + \gamma)$ must
satisfy $\omega < 0$. -/
theorem neg_of_le_sirsiVaccineThreshold_of_R0_lt_one {μ γ α θ β₁ β₂ ω : ℝ}
    (hμγ : 0 < μ + γ) (hR₀ : sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1)
    (hω : ω ≤ sirsiVaccineThreshold μ γ α θ β₁ β₂) : ω < 0 := by
  rw [sirsiVaccineThreshold_def] at hω
  exact hω.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hR₀) hμγ)

/-- When $R_0 < 1$, the endemic equilibrium `Papers.arxiv_2104_07402.sirsiVaccineEndemic` can lie
in `Papers.arxiv_2104_07402.sirsiReducedSimplex` only for negative (unphysical) values
$\omega < 0$. -/
theorem neg_of_sirsiVaccineEndemic_mem_of_R0_lt_one {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hR₀ : sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1)
    (hmem : sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∈ sirsiReducedSimplex) : ω < 0 :=
  neg_of_le_sirsiVaccineThreshold_of_R0_lt_one (add_pos_of_pos_of_nonneg hμ hγ) hR₀
    (le_sirsiVaccineThreshold_of_sirsiVaccineEndemic_mem hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hmem)

/-- When $R_0 < 1$ under epidemiological parameter bounds ($0 < \mu$, $0 < \alpha$, $\theta < 1$,
$0 \le \beta_1, \beta_2$), the endemic equilibrium `Papers.arxiv_2104_07402.sirsiVaccineEndemic`
never belongs to `Papers.arxiv_2104_07402.sirsiReducedSimplex` for any $\omega \in \mathbb{R}$
(since $s^\ast = 1 / R_0 > 1$). -/
theorem sirsiVaccineEndemic_notMem_sirsiReducedSimplex_of_R0_lt_one
    {μ γ α θ β₁ β₂ β₃ : ℝ} (ω : ℝ)
    (hμ : 0 < μ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (hR₀ : sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1) :
    sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∉ sirsiReducedSimplex := by
  intro hmem
  rcases mem_sirsiReducedSimplex_iff.mp hmem with ⟨_, hx1, hx2, hsum⟩
  have hβ : 0 < β₁ + β₂ + μ := add_pos_of_nonneg_of_pos (add_nonneg hβ₁ hβ₂) hμ
  have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
  rw [sirsiBasicReproductionNumber_def, div_lt_one hβ] at hR₀
  have hx0 : 1 < sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 0 := by
    rw [sirsiVaccineEndemic_apply_zero, one_lt_div hαθ]
    exact hR₀
  linarith

/-- **Simplex feasibility characterization of `Papers.arxiv_2104_07402.sirsiVaccineEndemic`**
for nonnegative vaccination rates $0 \le \omega$: `Papers.arxiv_2104_07402.sirsiVaccineEndemic`
belongs to `Papers.arxiv_2104_07402.sirsiReducedSimplex` if and only if
$\omega \le (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`). -/
theorem sirsiVaccineEndemic_mem_sirsiReducedSimplex_iff {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω) :
    sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∈ sirsiReducedSimplex ↔
      ω ≤ sirsiVaccineThreshold μ γ α θ β₁ β₂ := by
  refine ⟨le_sirsiVaccineThreshold_of_sirsiVaccineEndemic_mem hμ hγ hα hθ hβ₁ hβ₂ hβ₃, fun hle ↦ ?_⟩
  have hψ : 0 ≤ sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω :=
    (sirsiVaccinePsi_nonneg_iff ω hμ hγ hα hθ hβ₁ hβ₂ hβ₃).mpr hle
  have hαθ : 0 < α * (1 - θ) := mul_pos hα (sub_pos.mpr hθ)
  have hβ : 0 < β₁ + β₂ + μ := add_pos_of_nonneg_of_pos (add_nonneg hβ₁ hβ₂) hμ
  have hβ₃μ : 0 < β₃ + μ := add_pos_of_nonneg_of_pos hβ₃ hμ
  have hγμ : 0 < γ + μ := add_pos_of_nonneg_of_pos hγ hμ
  have hD : 0 < (β₁ + β₂ + γ + μ) * (β₃ + μ) + β₂ * γ :=
    sirsiVaccinePsi_denom_pos hμ hγ hβ₁ hβ₂ hβ₃
  set x := sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω
  have hx0 : 0 ≤ x 0 := (div_pos hβ hαθ).le
  have hx1 : 0 ≤ x 1 := mul_nonneg hβ₃μ.le hψ
  have hx2 : 0 ≤ x 2 := mul_nonneg hβ₂ hψ
  have hr : 0 ≤ sirsiRecoveredCoord x := by
    rw [sirsiRecoveredCoord_sirsiVaccineEndemic ω hγμ.ne' hαθ.ne' hD.ne']
    exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg hβ₁ hx1) (mul_nonneg hβ₃ hx2))
      (mul_nonneg hω hx0)) hγμ.le
  rw [sirsiRecoveredCoord_apply] at hr
  rw [mem_sirsiReducedSimplex_iff]
  exact ⟨hx0, hx1, hx2, by linarith⟩

/-- **Strict endemic feasibility characterization**: for $0 \le \omega$,
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` lies in
`Papers.arxiv_2104_07402.sirsiReducedSimplex` with strictly positive infected fraction $i^\ast >
0$ if and only if $\omega < (R_0 - 1)(\mu + \gamma)$
(`Papers.arxiv_2104_07402.sirsiVaccineThreshold`). -/
theorem sirsiVaccineEndemic_mem_sirsiReducedSimplex_and_pos_iff {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω) :
    sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∈ sirsiReducedSimplex ∧
        0 < sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 1 ↔
      ω < sirsiVaccineThreshold μ γ α θ β₁ β₂ := by
  have hβ₃μ : 0 < β₃ + μ := add_pos_of_nonneg_of_pos hβ₃ hμ
  rw [sirsiVaccineEndemic_mem_sirsiReducedSimplex_iff hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hω,
    sirsiVaccineEndemic_apply_one, mul_pos_iff_of_pos_left hβ₃μ,
    sirsiVaccinePsi_pos_iff ω hμ hγ hα hθ hβ₁ hβ₂ hβ₃]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

/-- **Transcritical coincidence of $P_{e2}$ and $P_{df2}$**: when $\mu + \gamma + \omega \ne 0$,
$\alpha(1 - \theta) \ne 0$, and $\beta_1 + \beta_2 + \mu \ne 0$, the endemic equilibrium
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` equals
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` if and only if
$\omega = (R_0 - 1)(\mu + \gamma)$ (`Papers.arxiv_2104_07402.sirsiVaccineThreshold`). -/
theorem sirsiVaccineEndemic_eq_sirsiVaccineDiseaseFree_iff {μ γ α θ β₁ β₂ : ℝ} (β₃ : ℝ) {ω : ℝ}
    (hμγω : μ + γ + ω ≠ 0) (hαθ : α * (1 - θ) ≠ 0) (hβ : β₁ + β₂ + μ ≠ 0) :
    sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω = sirsiVaccineDiseaseFree μ γ ω ↔
      ω = sirsiVaccineThreshold μ γ α θ β₁ β₂ := by
  constructor
  · intro heq
    have h0 : sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 0 = sirsiVaccineDiseaseFree μ γ ω 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) heq
    simp only [sirsiVaccineEndemic_apply_zero, sirsiVaccineDiseaseFree_apply_zero] at h0
    rw [div_eq_div_iff hαθ hμγω] at h0
    have hnum : (β₁ + β₂ + μ) * (sirsiVaccineThreshold μ γ α θ β₁ β₂ - ω) = 0 := by
      rw [← sirsiVaccinePsi_num_eq_mul_sub α θ ω hβ]
      linear_combination -h0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left hβ)).symm
  · intro hω
    have hnum : α * (1 - θ) * (γ + μ) - (β₁ + β₂ + μ) * (γ + μ + ω) = 0 := by
      rw [sirsiVaccinePsi_num_eq_mul_sub α θ ω hβ, hω, sub_self, mul_zero]
    have hψ : sirsiVaccinePsi μ γ α θ β₁ β₂ β₃ ω = 0 := by
      rw [sirsiVaccinePsi_def, hnum, zero_div]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, sirsiVaccineEndemic_apply_zero,
        sirsiVaccineDiseaseFree_apply_zero]
      rw [div_eq_div_iff hαθ hμγω]
      linear_combination -hnum
    · simp [hψ]
    · simp [hψ]

/-- In the supercritical vaccination regime $\omega > (R_0 - 1)(\mu + \gamma)$ with nonnegative
vaccination rate, `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is the **unique** equilibrium
of `Papers.arxiv_2104_07402.sirsiVaccineReducedField` in
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem sirsiVaccineReducedField_eq_zero_and_mem_iff_of_gt {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 ≤ γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω)
    (hgt : sirsiVaccineThreshold μ γ α θ β₁ β₂ < ω)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x = 0 ∧ x ∈ sirsiReducedSimplex ↔
      x = sirsiVaccineDiseaseFree μ γ ω := by
  rw [sirsiVaccineReducedField_eq_zero_iff hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hω]
  refine ⟨fun ⟨heq, hmem⟩ ↦ heq.elim id fun hx ↦ ?_, fun hx ↦ ?_⟩
  · subst hx
    exact absurd (le_sirsiVaccineThreshold_of_sirsiVaccineEndemic_mem hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hmem)
      (not_le.mpr hgt)
  · subst hx
    exact ⟨Or.inl rfl,
      sirsiVaccineDiseaseFree_mem_sirsiReducedSimplex (add_pos_of_pos_of_nonneg hμ hγ) hω⟩

end EquilibriaAndThreshold

/-! ## 2. Jacobian Matrix as Genuine Fréchet Derivative -/

section Jacobian

/-- The $3 \times 3$ Jacobian matrix of `Papers.arxiv_2104_07402.sirsiVaccineReducedField` at
$x = (s^\ast, i^\ast, s_{\mathrm{ick}}^\ast) \in \mathbb{R}^3$. -/
def sirsiVaccineJacobian (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![-α * (1 - θ) * x 1 - (μ + γ + ω), -α * (1 - θ) * x 0 - γ, -γ],
      ![α * (1 - θ) * x 1, α * (1 - θ) * x 0 - (β₁ + β₂ + μ), 0],
      ![0, β₂, -(β₃ + μ)]]

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiVaccineJacobian`. -/
theorem sirsiVaccineJacobian_def (μ γ α θ β₁ β₂ β₃ ω : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x = Matrix.of
      ![![-α * (1 - θ) * x 1 - (μ + γ + ω), -α * (1 - θ) * x 0 - γ, -γ],
        ![α * (1 - θ) * x 1, α * (1 - θ) * x 0 - (β₁ + β₂ + μ), 0],
        ![0, β₂, -(β₃ + μ)]] := by rfl

@[simp, grind =] theorem sirsiVaccineJacobian_apply_zero_zero (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x 0 0 =
      -α * (1 - θ) * x 1 - (μ + γ + ω) := by rfl
@[simp, grind =] theorem sirsiVaccineJacobian_apply_zero_one (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x 0 1 = -α * (1 - θ) * x 0 - γ := by rfl
@[simp, grind =] theorem sirsiVaccineJacobian_apply_zero_two (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x 0 2 = -γ := by rfl
@[simp, grind =] theorem sirsiVaccineJacobian_apply_one_zero (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x 1 0 = α * (1 - θ) * x 1 := by rfl
@[simp, grind =] theorem sirsiVaccineJacobian_apply_one_one (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x 1 1 =
      α * (1 - θ) * x 0 - (β₁ + β₂ + μ) := by rfl
@[simp, grind =] theorem sirsiVaccineJacobian_apply_one_two (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x 1 2 = 0 := by rfl
@[simp, grind =] theorem sirsiVaccineJacobian_apply_two_zero (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x 2 0 = 0 := by rfl
@[simp, grind =] theorem sirsiVaccineJacobian_apply_two_one (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x 2 1 = β₂ := by rfl
@[simp, grind =] theorem sirsiVaccineJacobian_apply_two_two (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x 2 2 = -(β₃ + μ) := by rfl

private lemma hasFDerivAt_euclidean_of_coord {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hcoord : ∀ i : Fin n,
      HasFDerivAt (fun y ↦ f y i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) x) :
    HasFDerivAt f L x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hf : f = (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘ fun y i ↦ f y i := by
    ext y i; rfl
  have hL : L = (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      (ContinuousLinearMap.pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp L) := by
    ext h i; rfl
  rw [hf, hL]
  exact (e.symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).hasFDerivAt.comp x
    (hasFDerivAt_pi.mpr hcoord)

/-- **Fréchet derivative of `Papers.arxiv_2104_07402.sirsiVaccineReducedField`**: at every state
$x \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;3)$, the Fréchet derivative of
`Papers.arxiv_2104_07402.sirsiVaccineReducedField` is
`Matrix.toEuclideanCLM (Papers.arxiv_2104_07402.sirsiVaccineJacobian ... x)`. -/
theorem hasFDerivAt_sirsiVaccineReducedField (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x)) x := by
  have p0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have p1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have p2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hp (j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
      EuclideanSpace.proj (𝕜 := ℝ) j v = v j := rfl
  refine hasFDerivAt_euclidean_of_coord fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sirsiVaccineReducedField_apply_zero]
    refine (((((hasFDerivAt_const (μ + γ) x).sub ((p0.const_mul (α * (1 - θ))).mul p1)).sub
      (p0.const_mul (μ + γ + ω))).sub (p1.const_mul γ)).sub (p2.const_mul γ)).congr_fderiv ?_
    ext h
    simp only [sub_apply, add_apply, smul_apply, zero_apply, ContinuousLinearMap.comp_apply, hp,
      Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three,
      sirsiVaccineJacobian_apply_zero_zero, sirsiVaccineJacobian_apply_zero_one,
      sirsiVaccineJacobian_apply_zero_two, smul_eq_mul]
    ring
  · simp only [Fin.mk_one, Fin.isValue, sirsiVaccineReducedField_apply_one]
    refine (((p0.const_mul (α * (1 - θ))).mul p1).sub
      (p1.const_mul (β₁ + β₂ + μ))).congr_fderiv ?_
    ext h
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, hp,
      Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three,
      sirsiVaccineJacobian_apply_one_zero, sirsiVaccineJacobian_apply_one_one,
      sirsiVaccineJacobian_apply_one_two, smul_eq_mul]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, sirsiVaccineReducedField_apply_two]
    refine ((p1.const_mul β₂).sub (p2.const_mul (β₃ + μ))).congr_fderiv ?_
    ext h
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, hp,
      Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three,
      sirsiVaccineJacobian_apply_two_zero, sirsiVaccineJacobian_apply_two_one,
      sirsiVaccineJacobian_apply_two_two, smul_eq_mul]
    ring

/-- Explicit `fderiv` evaluation formula for
`Papers.arxiv_2104_07402.sirsiVaccineReducedField`. -/
@[simp, grind =] theorem fderiv_sirsiVaccineReducedField (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsiVaccineJacobian μ γ α θ β₁ β₂ β₃ ω x) :=
  (hasFDerivAt_sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x).fderiv

end Jacobian

end Papers.arxiv_2104_07402
