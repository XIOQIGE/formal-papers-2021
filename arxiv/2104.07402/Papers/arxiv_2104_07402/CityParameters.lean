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

public import Papers.arxiv_2104_07402.SIRSiVaccineEquilibria

/-!
# Municipal Fitted Parameters, Reproduction Numbers, and Thresholds (`arXiv:2104.07402v1`)

This module formalizes the least-squares fitted parameter sets, normalized initial states, global
forward well-posedness, basic reproduction numbers, critical social-distancing and vaccination
thresholds, and cross-city comparisons for Santos, Campinas, and São Paulo from Sections 4–6 of
Cristiane M. Batistela, Diego P. F. Correa, Átila M Bueno, and José R. C. Piqueira,
*SIRSi-Vaccine dynamical model for Covid-19 pandemic* (`arXiv:2104.07402v1`).

## Main declarations

- **Fitted municipal parameters, initial states & global well-posedness**:
  `Papers.arxiv_2104_07402.santosMu`–`Papers.arxiv_2104_07402.santosInit`,
  `Papers.arxiv_2104_07402.campinasMu`–`Papers.arxiv_2104_07402.campinasInit`,
  `Papers.arxiv_2104_07402.saoPauloMu`–`Papers.arxiv_2104_07402.saoPauloInit`,
  `Papers.arxiv_2104_07402.santos_rates_pos`,
  `Papers.arxiv_2104_07402.campinas_rates_pos`,
  `Papers.arxiv_2104_07402.saoPaulo_rates_pos`,
  `Papers.arxiv_2104_07402.santosInit_mem_sirsiReducedSimplex`,
  `Papers.arxiv_2104_07402.campinasInit_mem_sirsiReducedSimplex`,
  `Papers.arxiv_2104_07402.saoPauloInit_mem_sirsiReducedSimplex`,
  `Papers.arxiv_2104_07402.sirsiRecoveredCoord_santosInit`,
  `Papers.arxiv_2104_07402.sirsiRecoveredCoord_campinasInit`,
  `Papers.arxiv_2104_07402.sirsiRecoveredCoord_saoPauloInit`,
  `Papers.arxiv_2104_07402.exists_unique_globalForwardODESol_santos`,
  `Papers.arxiv_2104_07402.exists_unique_globalForwardODESol_campinas`,
  `Papers.arxiv_2104_07402.exists_unique_globalForwardODESol_saoPaulo`.
- **Reproduction numbers, critical thresholds & cross-city comparisons**:
  `Papers.arxiv_2104_07402.santosR0`,
  `Papers.arxiv_2104_07402.campinasR0`,
  `Papers.arxiv_2104_07402.saoPauloR0`,
  `Papers.arxiv_2104_07402.santosOmegaCrit`,
  `Papers.arxiv_2104_07402.campinasOmegaCrit`,
  `Papers.arxiv_2104_07402.saoPauloOmegaCrit`,
  `Papers.arxiv_2104_07402.santosThetaCrit`,
  `Papers.arxiv_2104_07402.campinasThetaCrit`,
  `Papers.arxiv_2104_07402.saoPauloThetaCrit`,
  `Papers.arxiv_2104_07402.santosR0_eq`,
  `Papers.arxiv_2104_07402.santosR0_bounds`,
  `Papers.arxiv_2104_07402.one_lt_santosR0`,
  `Papers.arxiv_2104_07402.campinasR0_eq`,
  `Papers.arxiv_2104_07402.campinasR0_bounds`,
  `Papers.arxiv_2104_07402.one_lt_campinasR0`,
  `Papers.arxiv_2104_07402.saoPauloR0_eq`,
  `Papers.arxiv_2104_07402.saoPauloR0_bounds`,
  `Papers.arxiv_2104_07402.one_lt_saoPauloR0`,
  `Papers.arxiv_2104_07402.santosOmegaCrit_eq`,
  `Papers.arxiv_2104_07402.santosOmegaCrit_bounds`,
  `Papers.arxiv_2104_07402.santosOmegaCrit_pos`,
  `Papers.arxiv_2104_07402.campinasOmegaCrit_eq`,
  `Papers.arxiv_2104_07402.campinasOmegaCrit_bounds`,
  `Papers.arxiv_2104_07402.campinasOmegaCrit_pos`,
  `Papers.arxiv_2104_07402.saoPauloOmegaCrit_eq`,
  `Papers.arxiv_2104_07402.saoPauloOmegaCrit_bounds`,
  `Papers.arxiv_2104_07402.saoPauloOmegaCrit_pos`,
  `Papers.arxiv_2104_07402.omegaCrit_ordering`,
  `Papers.arxiv_2104_07402.santos_gamma_ratios`,
  `Papers.arxiv_2104_07402.santosThetaCrit_eq`,
  `Papers.arxiv_2104_07402.santosThetaCrit_bounds`,
  `Papers.arxiv_2104_07402.campinasThetaCrit_eq`,
  `Papers.arxiv_2104_07402.campinasThetaCrit_bounds`,
  `Papers.arxiv_2104_07402.saoPauloThetaCrit_eq`,
  `Papers.arxiv_2104_07402.saoPauloThetaCrit_bounds`,
  `Papers.arxiv_2104_07402.one_half_lt_saoPauloThetaCrit`,
  `Papers.arxiv_2104_07402.santos_R0_lt_one_iff`,
  `Papers.arxiv_2104_07402.santos_R0_eq_one_iff`,
  `Papers.arxiv_2104_07402.santos_one_lt_R0_iff`,
  `Papers.arxiv_2104_07402.campinas_R0_lt_one_iff`,
  `Papers.arxiv_2104_07402.campinas_R0_eq_one_iff`,
  `Papers.arxiv_2104_07402.campinas_one_lt_R0_iff`,
  `Papers.arxiv_2104_07402.saoPaulo_R0_lt_one_iff`,
  `Papers.arxiv_2104_07402.saoPaulo_R0_eq_one_iff`,
  `Papers.arxiv_2104_07402.saoPaulo_one_lt_R0_iff`.

## Source correspondence

- Section 4 (``, `arXiv:2104.07402v1` lines 775–926):
  - ``: `Papers.arxiv_2104_07402.santosMu`–
    `Papers.arxiv_2104_07402.santosInit`,
    `Papers.arxiv_2104_07402.santos_rates_pos`,
    `Papers.arxiv_2104_07402.santosInit_mem_sirsiReducedSimplex`,
    `Papers.arxiv_2104_07402.sirsiRecoveredCoord_santosInit`,
    `Papers.arxiv_2104_07402.exists_unique_globalForwardODESol_santos`.
  - ``: `Papers.arxiv_2104_07402.campinasMu`–
    `Papers.arxiv_2104_07402.campinasInit`,
    `Papers.arxiv_2104_07402.campinas_rates_pos`,
    `Papers.arxiv_2104_07402.campinasInit_mem_sirsiReducedSimplex`,
    `Papers.arxiv_2104_07402.sirsiRecoveredCoord_campinasInit`,
    `Papers.arxiv_2104_07402.exists_unique_globalForwardODESol_campinas`.
  - ``: `Papers.arxiv_2104_07402.saoPauloMu`–
    `Papers.arxiv_2104_07402.saoPauloInit`,
    `Papers.arxiv_2104_07402.saoPaulo_rates_pos`,
    `Papers.arxiv_2104_07402.saoPauloInit_mem_sirsiReducedSimplex`,
    `Papers.arxiv_2104_07402.sirsiRecoveredCoord_saoPauloInit`,
    `Papers.arxiv_2104_07402.exists_unique_globalForwardODESol_saoPaulo`.
- Section 5 (``, lines 930–1145) & Section 6 (``,
  lines 1149–1181):
  - ``: `Papers.arxiv_2104_07402.santosR0`,
    `Papers.arxiv_2104_07402.santosR0_eq`, `Papers.arxiv_2104_07402.santosR0_bounds`,
    `Papers.arxiv_2104_07402.one_lt_santosR0`, `Papers.arxiv_2104_07402.santosOmegaCrit`,
    `Papers.arxiv_2104_07402.santosOmegaCrit_eq`,
    `Papers.arxiv_2104_07402.santosOmegaCrit_bounds`,
    `Papers.arxiv_2104_07402.santosOmegaCrit_pos`,
    `Papers.arxiv_2104_07402.santosThetaCrit`, `Papers.arxiv_2104_07402.santosThetaCrit_eq`,
    `Papers.arxiv_2104_07402.santosThetaCrit_bounds`,
    `Papers.arxiv_2104_07402.santos_R0_lt_one_iff`,
    `Papers.arxiv_2104_07402.santos_R0_eq_one_iff`,
    `Papers.arxiv_2104_07402.santos_one_lt_R0_iff`.
  - ``: `Papers.arxiv_2104_07402.campinasR0`,
    `Papers.arxiv_2104_07402.campinasR0_eq`, `Papers.arxiv_2104_07402.campinasR0_bounds`,
    `Papers.arxiv_2104_07402.one_lt_campinasR0`,
    `Papers.arxiv_2104_07402.campinasOmegaCrit`,
    `Papers.arxiv_2104_07402.campinasOmegaCrit_eq`,
    `Papers.arxiv_2104_07402.campinasOmegaCrit_bounds`,
    `Papers.arxiv_2104_07402.campinasOmegaCrit_pos`,
    `Papers.arxiv_2104_07402.campinasThetaCrit`,
    `Papers.arxiv_2104_07402.campinasThetaCrit_eq`,
    `Papers.arxiv_2104_07402.campinasThetaCrit_bounds`,
    `Papers.arxiv_2104_07402.campinas_R0_lt_one_iff`,
    `Papers.arxiv_2104_07402.campinas_R0_eq_one_iff`,
    `Papers.arxiv_2104_07402.campinas_one_lt_R0_iff`,
    `Papers.arxiv_2104_07402.santos_gamma_ratios`.
  - `` & ``:
    `Papers.arxiv_2104_07402.saoPauloR0`, `Papers.arxiv_2104_07402.saoPauloR0_eq`,
    `Papers.arxiv_2104_07402.saoPauloR0_bounds`,
    `Papers.arxiv_2104_07402.one_lt_saoPauloR0`,
    `Papers.arxiv_2104_07402.saoPauloOmegaCrit`,
    `Papers.arxiv_2104_07402.saoPauloOmegaCrit_eq`,
    `Papers.arxiv_2104_07402.saoPauloOmegaCrit_bounds`,
    `Papers.arxiv_2104_07402.saoPauloOmegaCrit_pos`,
    `Papers.arxiv_2104_07402.saoPauloThetaCrit`,
    `Papers.arxiv_2104_07402.saoPauloThetaCrit_eq`,
    `Papers.arxiv_2104_07402.saoPauloThetaCrit_bounds`,
    `Papers.arxiv_2104_07402.one_half_lt_saoPauloThetaCrit`,
    `Papers.arxiv_2104_07402.saoPaulo_R0_lt_one_iff`,
    `Papers.arxiv_2104_07402.saoPaulo_R0_eq_one_iff`,
    `Papers.arxiv_2104_07402.saoPaulo_one_lt_R0_iff`,
    `Papers.arxiv_2104_07402.omegaCrit_ordering`.
-/

public section

namespace Papers.arxiv_2104_07402

open ODE Set

/-! ## 1. Fitted Municipal Parameters, Initial States, and Global Forward Well-Posedness -/

section FittedParameters

/-- Fitted natural birth/mortality rate $\mu = 27 / 1000000$ for Santos. -/
noncomputable def santosMu : ℝ := 27 / 1000000
theorem santosMu_def : santosMu = 27 / 1000000 := by rfl
/-- Fitted immunity-loss / re-susceptibility rate $\gamma = 1 / 10$ for Santos. -/
noncomputable def santosGamma : ℝ := 1 / 10
theorem santosGamma_def : santosGamma = 1 / 10 := by rfl
/-- Fitted transmission rate $\alpha = 775985 / 1000000$ for Santos. -/
noncomputable def santosAlpha : ℝ := 775985 / 1000000
theorem santosAlpha_def : santosAlpha = 775985 / 1000000 := by rfl
/-- Fitted average social-distancing index $\theta = 415355 / 1000000$ for Santos. -/
noncomputable def santosTheta : ℝ := 415355 / 1000000
theorem santosTheta_def : santosTheta = 415355 / 1000000 := by rfl
/-- Fitted asymptomatic/mild recovery rate $\beta_1 = 1 / 5$ for Santos. -/
noncomputable def santosBeta1 : ℝ := 1 / 5
theorem santosBeta1_def : santosBeta1 = 1 / 5 := by rfl
/-- Fitted symptomatic/hospitalized progression rate $\beta_2 = 1 / 5$ for Santos. -/
noncomputable def santosBeta2 : ℝ := 1 / 5
theorem santosBeta2_def : santosBeta2 = 1 / 5 := by rfl
/-- Fitted symptomatic/hospitalized recovery rate $\beta_3 = 47847 / 1000000$ for Santos. -/
noncomputable def santosBeta3 : ℝ := 47847 / 1000000
theorem santosBeta3_def : santosBeta3 = 47847 / 1000000 := by rfl
/-- Normalized initial reduced state $(999754 / 1000000, 246 / 1000000, 0)$ for Santos. -/
noncomputable def santosInit : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![999754 / 1000000, 246 / 1000000, 0]
theorem santosInit_def : santosInit = WithLp.toLp 2 ![999754 / 1000000, 246 / 1000000, 0] := by rfl
@[simp, grind =] theorem santosInit_apply_zero : santosInit 0 = 999754 / 1000000 := by rfl
@[simp, grind =] theorem santosInit_apply_one : santosInit 1 = 246 / 1000000 := by rfl
@[simp, grind =] theorem santosInit_apply_two : santosInit 2 = 0 := by rfl

/-- Fitted natural birth/mortality rate $\mu = 34 / 1000000$ for Campinas. -/
noncomputable def campinasMu : ℝ := 34 / 1000000
theorem campinasMu_def : campinasMu = 34 / 1000000 := by rfl
/-- Fitted immunity-loss / re-susceptibility rate $\gamma = 38255 / 1000000$ for Campinas. -/
noncomputable def campinasGamma : ℝ := 38255 / 1000000
theorem campinasGamma_def : campinasGamma = 38255 / 1000000 := by rfl
/-- Fitted transmission rate $\alpha = 776520 / 1000000$ for Campinas. -/
noncomputable def campinasAlpha : ℝ := 776520 / 1000000
theorem campinasAlpha_def : campinasAlpha = 776520 / 1000000 := by rfl
/-- Fitted average social-distancing index $\theta = 414454 / 1000000$ for Campinas. -/
noncomputable def campinasTheta : ℝ := 414454 / 1000000
theorem campinasTheta_def : campinasTheta = 414454 / 1000000 := by rfl
/-- Fitted asymptomatic/mild recovery rate $\beta_1 = 1 / 5$ for Campinas. -/
noncomputable def campinasBeta1 : ℝ := 1 / 5
theorem campinasBeta1_def : campinasBeta1 = 1 / 5 := by rfl
/-- Fitted symptomatic/hospitalized progression rate $\beta_2 = 1 / 5$ for Campinas. -/
noncomputable def campinasBeta2 : ℝ := 1 / 5
theorem campinasBeta2_def : campinasBeta2 = 1 / 5 := by rfl
/-- Fitted symptomatic/hospitalized recovery rate $\beta_3 = 67 / 1000$ for Campinas. -/
noncomputable def campinasBeta3 : ℝ := 67 / 1000
theorem campinasBeta3_def : campinasBeta3 = 67 / 1000 := by rfl
/-- Normalized initial reduced state $(999883 / 1000000, 117 / 1000000, 0)$ for Campinas. -/
noncomputable def campinasInit : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![999883 / 1000000, 117 / 1000000, 0]
theorem campinasInit_def :
    campinasInit = WithLp.toLp 2 ![999883 / 1000000, 117 / 1000000, 0] := by rfl
@[simp, grind =] theorem campinasInit_apply_zero : campinasInit 0 = 999883 / 1000000 := by rfl
@[simp, grind =] theorem campinasInit_apply_one : campinasInit 1 = 117 / 1000000 := by rfl
@[simp, grind =] theorem campinasInit_apply_two : campinasInit 2 = 0 := by rfl

/-- Fitted natural birth/mortality rate $\mu = 36 / 1000000$ for São Paulo. -/
noncomputable def saoPauloMu : ℝ := 36 / 1000000
theorem saoPauloMu_def : saoPauloMu = 36 / 1000000 := by rfl
/-- Fitted immunity-loss / re-susceptibility rate $\gamma = 32774 / 1000000$ for São Paulo. -/
noncomputable def saoPauloGamma : ℝ := 32774 / 1000000
theorem saoPauloGamma_def : saoPauloGamma = 32774 / 1000000 := by rfl
/-- Fitted transmission rate $\alpha = 811656 / 1000000$ for São Paulo. -/
noncomputable def saoPauloAlpha : ℝ := 811656 / 1000000
theorem saoPauloAlpha_def : saoPauloAlpha = 811656 / 1000000 := by rfl
/-- Fitted average social-distancing index $\theta = 444603 / 1000000$ for São Paulo. -/
noncomputable def saoPauloTheta : ℝ := 444603 / 1000000
theorem saoPauloTheta_def : saoPauloTheta = 444603 / 1000000 := by rfl
/-- Fitted asymptomatic/mild recovery rate $\beta_1 = 1 / 5$ for São Paulo. -/
noncomputable def saoPauloBeta1 : ℝ := 1 / 5
theorem saoPauloBeta1_def : saoPauloBeta1 = 1 / 5 := by rfl
/-- Fitted symptomatic/hospitalized progression rate $\beta_2 = 1 / 5$ for São Paulo. -/
noncomputable def saoPauloBeta2 : ℝ := 1 / 5
theorem saoPauloBeta2_def : saoPauloBeta2 = 1 / 5 := by rfl
/-- Fitted symptomatic/hospitalized recovery rate $\beta_3 = 58792 / 1000000$ for São Paulo. -/
noncomputable def saoPauloBeta3 : ℝ := 58792 / 1000000
theorem saoPauloBeta3_def : saoPauloBeta3 = 58792 / 1000000 := by rfl
/-- Normalized initial reduced state $(999800 / 1000000, 200 / 1000000, 0)$ for São Paulo. -/
noncomputable def saoPauloInit : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![999800 / 1000000, 200 / 1000000, 0]
theorem saoPauloInit_def :
    saoPauloInit = WithLp.toLp 2 ![999800 / 1000000, 200 / 1000000, 0] := by rfl
@[simp, grind =] theorem saoPauloInit_apply_zero : saoPauloInit 0 = 999800 / 1000000 := by rfl
@[simp, grind =] theorem saoPauloInit_apply_one : saoPauloInit 1 = 200 / 1000000 := by rfl
@[simp, grind =] theorem saoPauloInit_apply_two : saoPauloInit 2 = 0 := by rfl

/-- Positivity of all fitted epidemiological rates and sub-unit social distancing $\theta < 1$ for
Santos (``). -/
theorem santos_rates_pos :
    0 < santosMu ∧ 0 < santosGamma ∧ 0 < santosAlpha ∧ santosTheta < 1 ∧
      0 < santosBeta1 ∧ 0 < santosBeta2 ∧ 0 < santosBeta3 := by
  rw [santosMu_def, santosGamma_def, santosAlpha_def, santosTheta_def, santosBeta1_def,
    santosBeta2_def, santosBeta3_def]; norm_num

/-- Positivity of all fitted epidemiological rates and sub-unit social distancing $\theta < 1$ for
Campinas (``). -/
theorem campinas_rates_pos :
    0 < campinasMu ∧ 0 < campinasGamma ∧ 0 < campinasAlpha ∧ campinasTheta < 1 ∧
      0 < campinasBeta1 ∧ 0 < campinasBeta2 ∧ 0 < campinasBeta3 := by
  rw [campinasMu_def, campinasGamma_def, campinasAlpha_def, campinasTheta_def, campinasBeta1_def,
    campinasBeta2_def, campinasBeta3_def]; norm_num

/-- Positivity of all fitted epidemiological rates and sub-unit social distancing $\theta < 1$ for
São Paulo (``). -/
theorem saoPaulo_rates_pos :
    0 < saoPauloMu ∧ 0 < saoPauloGamma ∧ 0 < saoPauloAlpha ∧ saoPauloTheta < 1 ∧
      0 < saoPauloBeta1 ∧ 0 < saoPauloBeta2 ∧ 0 < saoPauloBeta3 := by
  rw [saoPauloMu_def, saoPauloGamma_def, saoPauloAlpha_def, saoPauloTheta_def, saoPauloBeta1_def,
    saoPauloBeta2_def, saoPauloBeta3_def]; norm_num

/-- `Papers.arxiv_2104_07402.santosInit` belongs to
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem santosInit_mem_sirsiReducedSimplex : santosInit ∈ sirsiReducedSimplex := by
  rw [mem_sirsiReducedSimplex_iff, santosInit_apply_zero, santosInit_apply_one,
    santosInit_apply_two]; norm_num

/-- `Papers.arxiv_2104_07402.campinasInit` belongs to
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem campinasInit_mem_sirsiReducedSimplex : campinasInit ∈ sirsiReducedSimplex := by
  rw [mem_sirsiReducedSimplex_iff, campinasInit_apply_zero, campinasInit_apply_one,
    campinasInit_apply_two]; norm_num

/-- `Papers.arxiv_2104_07402.saoPauloInit` belongs to
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem saoPauloInit_mem_sirsiReducedSimplex : saoPauloInit ∈ sirsiReducedSimplex := by
  rw [mem_sirsiReducedSimplex_iff, saoPauloInit_apply_zero, saoPauloInit_apply_one,
    saoPauloInit_apply_two]; norm_num

/-- The initial recovered fraction `Papers.arxiv_2104_07402.sirsiRecoveredCoord` vanishes at
`Papers.arxiv_2104_07402.santosInit`. -/
theorem sirsiRecoveredCoord_santosInit : sirsiRecoveredCoord santosInit = 0 := by
  rw [sirsiRecoveredCoord_apply, santosInit_apply_zero, santosInit_apply_one, santosInit_apply_two]
  norm_num

/-- The initial recovered fraction `Papers.arxiv_2104_07402.sirsiRecoveredCoord` vanishes at
`Papers.arxiv_2104_07402.campinasInit`. -/
theorem sirsiRecoveredCoord_campinasInit : sirsiRecoveredCoord campinasInit = 0 := by
  rw [sirsiRecoveredCoord_apply, campinasInit_apply_zero, campinasInit_apply_one,
    campinasInit_apply_two]; norm_num

/-- The initial recovered fraction `Papers.arxiv_2104_07402.sirsiRecoveredCoord` vanishes at
`Papers.arxiv_2104_07402.saoPauloInit`. -/
theorem sirsiRecoveredCoord_saoPauloInit : sirsiRecoveredCoord saoPauloInit = 0 := by
  rw [sirsiRecoveredCoord_apply, saoPauloInit_apply_zero, saoPauloInit_apply_one,
    saoPauloInit_apply_two]; norm_num

/-- **Global forward existence and uniqueness for Santos** starting from
`Papers.arxiv_2104_07402.santosInit`. -/
theorem exists_unique_globalForwardODESol_santos (θ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsGlobalForwardODESol
        (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
          santosBeta1 santosBeta2 santosBeta3 ω) sirsiReducedSimplex santosInit x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGlobalForwardODESol
          (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
            santosBeta1 santosBeta2 santosBeta3 ω) univ santosInit y → EqOn y x (Ici 0) := by
  obtain ⟨hμ, hγ, -, -, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  exact exists_unique_globalForwardODESol_sirsiVaccineReduced santosAlpha θ
    hμ.le hγ.le hβ₁.le hβ₂.le hβ₃.le hω santosInit_mem_sirsiReducedSimplex

/-- **Global forward existence and uniqueness for Campinas** starting from
`Papers.arxiv_2104_07402.campinasInit`. -/
theorem exists_unique_globalForwardODESol_campinas (θ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsGlobalForwardODESol
        (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3 ω) sirsiReducedSimplex campinasInit x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGlobalForwardODESol
          (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha θ
            campinasBeta1 campinasBeta2 campinasBeta3 ω)
          univ campinasInit y → EqOn y x (Ici 0) := by
  obtain ⟨hμ, hγ, -, -, hβ₁, hβ₂, hβ₃⟩ := campinas_rates_pos
  exact exists_unique_globalForwardODESol_sirsiVaccineReduced campinasAlpha θ
    hμ.le hγ.le hβ₁.le hβ₂.le hβ₃.le hω campinasInit_mem_sirsiReducedSimplex

/-- **Global forward existence and uniqueness for São Paulo** starting from
`Papers.arxiv_2104_07402.saoPauloInit`. -/
theorem exists_unique_globalForwardODESol_saoPaulo (θ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsGlobalForwardODESol
        (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω) sirsiReducedSimplex saoPauloInit x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGlobalForwardODESol
          (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
            saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
          univ saoPauloInit y → EqOn y x (Ici 0) := by
  obtain ⟨hμ, hγ, -, -, hβ₁, hβ₂, hβ₃⟩ := saoPaulo_rates_pos
  exact exists_unique_globalForwardODESol_sirsiVaccineReduced saoPauloAlpha θ
    hμ.le hγ.le hβ₁.le hβ₂.le hβ₃.le hω saoPauloInit_mem_sirsiReducedSimplex

end FittedParameters

/-! ## 2. Baseline Reproduction Numbers, Critical Thresholds, and Cross-City Comparisons -/

section ThresholdsAndComparisons

/-- Baseline basic reproduction number $R_0$ for Santos at
`Papers.arxiv_2104_07402.santosTheta`. -/
noncomputable def santosR0 : ℝ :=
  sirsiBasicReproductionNumber santosMu santosAlpha santosTheta santosBeta1 santosBeta2
theorem santosR0_def :
    santosR0 =
      sirsiBasicReproductionNumber santosMu santosAlpha santosTheta santosBeta1 santosBeta2 := by
  rfl

/-- Baseline basic reproduction number $R_0$ for Campinas at
`Papers.arxiv_2104_07402.campinasTheta`. -/
noncomputable def campinasR0 : ℝ :=
  sirsiBasicReproductionNumber campinasMu campinasAlpha campinasTheta campinasBeta1 campinasBeta2
theorem campinasR0_def :
    campinasR0 = sirsiBasicReproductionNumber
      campinasMu campinasAlpha campinasTheta campinasBeta1 campinasBeta2 := by rfl

/-- Baseline basic reproduction number $R_0$ for São Paulo at
`Papers.arxiv_2104_07402.saoPauloTheta`. -/
noncomputable def saoPauloR0 : ℝ :=
  sirsiBasicReproductionNumber saoPauloMu saoPauloAlpha saoPauloTheta saoPauloBeta1 saoPauloBeta2
theorem saoPauloR0_def :
    saoPauloR0 = sirsiBasicReproductionNumber
      saoPauloMu saoPauloAlpha saoPauloTheta saoPauloBeta1 saoPauloBeta2 := by rfl

/-- Critical vaccination threshold $\omega_{\mathrm{crit}} = (R_0 - 1)(\mu + \gamma)$ for Santos. -/
noncomputable def santosOmegaCrit : ℝ :=
  sirsiVaccineThreshold santosMu santosGamma santosAlpha santosTheta santosBeta1 santosBeta2
theorem santosOmegaCrit_def :
    santosOmegaCrit =
      sirsiVaccineThreshold
        santosMu santosGamma santosAlpha santosTheta santosBeta1 santosBeta2 := by rfl

/-- Critical vaccination threshold $\omega_{\mathrm{crit}} = (R_0 - 1)(\mu + \gamma)$ for
Campinas. -/
noncomputable def campinasOmegaCrit : ℝ :=
  sirsiVaccineThreshold
    campinasMu campinasGamma campinasAlpha campinasTheta campinasBeta1 campinasBeta2
theorem campinasOmegaCrit_def :
    campinasOmegaCrit =
      sirsiVaccineThreshold
        campinasMu campinasGamma campinasAlpha campinasTheta campinasBeta1 campinasBeta2 := by rfl

/-- Critical vaccination threshold $\omega_{\mathrm{crit}} = (R_0 - 1)(\mu + \gamma)$ for
São Paulo. -/
noncomputable def saoPauloOmegaCrit : ℝ :=
  sirsiVaccineThreshold
    saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta saoPauloBeta1 saoPauloBeta2
theorem saoPauloOmegaCrit_def :
    saoPauloOmegaCrit =
      sirsiVaccineThreshold
        saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta saoPauloBeta1 saoPauloBeta2 := by rfl

/-- Critical vaccination-free social-distancing threshold for Santos. -/
noncomputable def santosThetaCrit : ℝ := 1 - (santosBeta1 + santosBeta2 + santosMu) / santosAlpha
theorem santosThetaCrit_def :
    santosThetaCrit = 1 - (santosBeta1 + santosBeta2 + santosMu) / santosAlpha := by rfl

/-- Critical vaccination-free social-distancing threshold for Campinas. -/
noncomputable def campinasThetaCrit : ℝ :=
  1 - (campinasBeta1 + campinasBeta2 + campinasMu) / campinasAlpha
theorem campinasThetaCrit_def :
    campinasThetaCrit = 1 - (campinasBeta1 + campinasBeta2 + campinasMu) / campinasAlpha := by rfl

/-- Critical vaccination-free social-distancing threshold for São Paulo. -/
noncomputable def saoPauloThetaCrit : ℝ :=
  1 - (saoPauloBeta1 + saoPauloBeta2 + saoPauloMu) / saoPauloAlpha
theorem saoPauloThetaCrit_def :
    saoPauloThetaCrit = 1 - (saoPauloBeta1 + saoPauloBeta2 + saoPauloMu) / saoPauloAlpha := by rfl

/-- Exact reduced rational formula for `Papers.arxiv_2104_07402.santosR0`. -/
theorem santosR0_eq : santosR0 = 18147030013 / 16001080000 := by
  rw [santosR0_def, sirsiBasicReproductionNumber_def, santosMu_def, santosAlpha_def,
    santosTheta_def, santosBeta1_def, santosBeta2_def]; norm_num

/-- Three-decimal enclosure $1.134 < R_0 < 1.135$ for `Papers.arxiv_2104_07402.santosR0`. -/
theorem santosR0_bounds : 1134 / 1000 < santosR0 ∧ santosR0 < 1135 / 1000 := by
  rw [santosR0_eq]; norm_num

/-- At baseline social distancing, Santos is supercritical ($1 < R_0$). -/
theorem one_lt_santosR0 : 1 < santosR0 := by linarith [santosR0_bounds.1]

/-- Exact reduced rational formula for `Papers.arxiv_2104_07402.campinasR0`. -/
theorem campinasR0_eq : campinasR0 = 5683602249 / 5000425000 := by
  rw [campinasR0_def, sirsiBasicReproductionNumber_def, campinasMu_def, campinasAlpha_def,
    campinasTheta_def, campinasBeta1_def, campinasBeta2_def]; norm_num

/-- Three-decimal enclosure $1.136 < R_0 < 1.137$ for `Papers.arxiv_2104_07402.campinasR0`. -/
theorem campinasR0_bounds : 1136 / 1000 < campinasR0 ∧ campinasR0 < 1137 / 1000 := by
  rw [campinasR0_eq]; norm_num

/-- At baseline social distancing, Campinas is supercritical ($1 < R_0$). -/
theorem one_lt_campinasR0 : 1 < campinasR0 := by linarith [campinasR0_bounds.1]

/-- Exact reduced rational formula for `Papers.arxiv_2104_07402.saoPauloR0`. -/
theorem saoPauloR0_eq : saoPauloR0 = 56348913429 / 50004500000 := by
  rw [saoPauloR0_def, sirsiBasicReproductionNumber_def, saoPauloMu_def, saoPauloAlpha_def,
    saoPauloTheta_def, saoPauloBeta1_def, saoPauloBeta2_def]; norm_num

/-- Three-decimal enclosure $1.126 < R_0 < 1.127$ for `Papers.arxiv_2104_07402.saoPauloR0`. -/
theorem saoPauloR0_bounds : 1126 / 1000 < saoPauloR0 ∧ saoPauloR0 < 1127 / 1000 := by
  rw [saoPauloR0_eq]; norm_num

/-- At baseline social distancing, São Paulo is supercritical ($1 < R_0$). -/
theorem one_lt_saoPauloR0 : 1 < saoPauloR0 := by linarith [saoPauloR0_bounds.1]

/-- Exact reduced rational formula for `Papers.arxiv_2104_07402.santosOmegaCrit`. -/
theorem santosOmegaCrit_eq : santosOmegaCrit = 214652941950351 / 16001080000000000 := by
  rw [santosOmegaCrit_def, sirsiVaccineThreshold_def, ← santosR0_def, santosR0_eq,
    santosMu_def, santosGamma_def]; norm_num

/-- Tight enclosure $0.0134 < \omega_{\mathrm{crit}} < 0.0135$ for
`Papers.arxiv_2104_07402.santosOmegaCrit`. -/
theorem santosOmegaCrit_bounds : 134 / 10000 < santosOmegaCrit ∧ santosOmegaCrit < 135 / 10000 := by
  rw [santosOmegaCrit_eq]; norm_num

/-- Strict positivity of `Papers.arxiv_2104_07402.santosOmegaCrit`. -/
theorem santosOmegaCrit_pos : 0 < santosOmegaCrit := by linarith [santosOmegaCrit_bounds.1]

/-- Exact reduced rational formula for `Papers.arxiv_2104_07402.campinasOmegaCrit`. -/
theorem campinasOmegaCrit_eq : campinasOmegaCrit = 26158173686961 / 5000425000000000 := by
  rw [campinasOmegaCrit_def, sirsiVaccineThreshold_def, ← campinasR0_def, campinasR0_eq,
    campinasMu_def, campinasGamma_def]; norm_num

/-- Tight enclosure $0.0052 < \omega_{\mathrm{crit}} < 0.0053$ for
`Papers.arxiv_2104_07402.campinasOmegaCrit`. -/
theorem campinasOmegaCrit_bounds :
    52 / 10000 < campinasOmegaCrit ∧ campinasOmegaCrit < 53 / 10000 := by
  rw [campinasOmegaCrit_eq]; norm_num

/-- Strict positivity of `Papers.arxiv_2104_07402.campinasOmegaCrit`. -/
theorem campinasOmegaCrit_pos : 0 < campinasOmegaCrit := by linarith [campinasOmegaCrit_bounds.1]

/-- Exact reduced rational formula for `Papers.arxiv_2104_07402.saoPauloOmegaCrit`. -/
theorem saoPauloOmegaCrit_eq : saoPauloOmegaCrit = 20816020460549 / 5000450000000000 := by
  rw [saoPauloOmegaCrit_def, sirsiVaccineThreshold_def, ← saoPauloR0_def, saoPauloR0_eq,
    saoPauloMu_def, saoPauloGamma_def]; norm_num

/-- Tight enclosure $0.0041 < \omega_{\mathrm{crit}} < 0.0042$ for
`Papers.arxiv_2104_07402.saoPauloOmegaCrit`. -/
theorem saoPauloOmegaCrit_bounds :
    41 / 10000 < saoPauloOmegaCrit ∧ saoPauloOmegaCrit < 42 / 10000 := by
  rw [saoPauloOmegaCrit_eq]; norm_num

/-- Strict positivity of `Papers.arxiv_2104_07402.saoPauloOmegaCrit`. -/
theorem saoPauloOmegaCrit_pos : 0 < saoPauloOmegaCrit := by linarith [saoPauloOmegaCrit_bounds.1]

/-- **Cross-city critical vaccination-threshold ordering**:
$\omega_{\mathrm{crit}}^{\mathrm{SP}} < \omega_{\mathrm{crit}}^{\mathrm{Camp}} <
\omega_{\mathrm{crit}}^{\mathrm{Santos}}$. -/
theorem omegaCrit_ordering :
    saoPauloOmegaCrit < campinasOmegaCrit ∧ campinasOmegaCrit < santosOmegaCrit :=
  ⟨by linarith [saoPauloOmegaCrit_bounds.2, campinasOmegaCrit_bounds.1],
    by linarith [campinasOmegaCrit_bounds.2, santosOmegaCrit_bounds.1]⟩

/-- **Cross-city re-susceptibility gain comparisons**: $2.6 < \gamma_{\mathrm{Santos}} /
\gamma_{\mathrm{Camp}} < 2.62$ and $3 < \gamma_{\mathrm{Santos}} / \gamma_{\mathrm{SP}}$. -/
theorem santos_gamma_ratios :
    26 / 10 < santosGamma / campinasGamma ∧
      santosGamma / campinasGamma < 262 / 100 ∧
      3 < santosGamma / saoPauloGamma := by
  rw [santosGamma_def, campinasGamma_def, saoPauloGamma_def]; norm_num

/-- Exact reduced rational formula $\theta_{\mathrm{crit}} = 375958 / 775985$ for
`Papers.arxiv_2104_07402.santosThetaCrit`. -/
theorem santosThetaCrit_eq : santosThetaCrit = 375958 / 775985 := by
  rw [santosThetaCrit_def, santosBeta1_def, santosBeta2_def, santosMu_def, santosAlpha_def]
  norm_num

/-- Four-decimal enclosure $0.4844 < \theta_{\mathrm{crit}} < 0.4845$ for
`Papers.arxiv_2104_07402.santosThetaCrit`. -/
theorem santosThetaCrit_bounds :
    4844 / 10000 < santosThetaCrit ∧ santosThetaCrit < 4845 / 10000 := by
  rw [santosThetaCrit_eq]; norm_num

/-- Exact reduced rational formula $\theta_{\mathrm{crit}} = 188243 / 388260$ for
`Papers.arxiv_2104_07402.campinasThetaCrit`. -/
theorem campinasThetaCrit_eq : campinasThetaCrit = 188243 / 388260 := by
  rw [campinasThetaCrit_def, campinasBeta1_def, campinasBeta2_def, campinasMu_def,
    campinasAlpha_def]; norm_num

/-- Four-decimal enclosure $0.4848 < \theta_{\mathrm{crit}} < 0.4849$ for
`Papers.arxiv_2104_07402.campinasThetaCrit`. -/
theorem campinasThetaCrit_bounds :
    4848 / 10000 < campinasThetaCrit ∧ campinasThetaCrit < 4849 / 10000 := by
  rw [campinasThetaCrit_eq]; norm_num

/-- Exact reduced rational formula $\theta_{\mathrm{crit}} = 102905 / 202914$ for
`Papers.arxiv_2104_07402.saoPauloThetaCrit`. -/
theorem saoPauloThetaCrit_eq : saoPauloThetaCrit = 102905 / 202914 := by
  rw [saoPauloThetaCrit_def, saoPauloBeta1_def, saoPauloBeta2_def, saoPauloMu_def,
    saoPauloAlpha_def]; norm_num

/-- Four-decimal enclosure $0.5071 < \theta_{\mathrm{crit}} < 0.5072$ for
`Papers.arxiv_2104_07402.saoPauloThetaCrit`. -/
theorem saoPauloThetaCrit_bounds :
    5071 / 10000 < saoPauloThetaCrit ∧ saoPauloThetaCrit < 5072 / 10000 := by
  rw [saoPauloThetaCrit_eq]; norm_num

/-- For São Paulo, `Papers.arxiv_2104_07402.saoPauloThetaCrit` strictly exceeds $1 / 2$. -/
theorem one_half_lt_saoPauloThetaCrit : 1 / 2 < saoPauloThetaCrit := by
  linarith [saoPauloThetaCrit_bounds.1]

private lemma r0_lt_one_iff_thetaCrit_lt {μ α β₁ β₂ : ℝ} (hα : 0 < α) (hβ : 0 < β₁ + β₂ + μ)
    (θ : ℝ) :
    sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1 ↔ 1 - (β₁ + β₂ + μ) / α < θ := by
  rw [sirsiBasicReproductionNumber_def, div_lt_one hβ, ← lt_div_iff₀' hα]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma one_lt_r0_iff_lt_thetaCrit {μ α β₁ β₂ : ℝ} (hα : 0 < α) (hβ : 0 < β₁ + β₂ + μ)
    (θ : ℝ) :
    1 < sirsiBasicReproductionNumber μ α θ β₁ β₂ ↔ θ < 1 - (β₁ + β₂ + μ) / α := by
  rw [sirsiBasicReproductionNumber_def, one_lt_div hβ, ← div_lt_iff₀' hα]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma r0_eq_one_iff_eq_thetaCrit {μ α β₁ β₂ : ℝ} (hα : 0 < α) (hβ : 0 < β₁ + β₂ + μ)
    (θ : ℝ) :
    sirsiBasicReproductionNumber μ α θ β₁ β₂ = 1 ↔ θ = 1 - (β₁ + β₂ + μ) / α := by
  refine ⟨fun h ↦ le_antisymm (not_lt.mp fun hgt ↦ ?_) (not_lt.mp fun hlt ↦ ?_),
    fun h ↦ le_antisymm (not_lt.mp fun hgt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)⟩
  · exact (ne_of_lt ((r0_lt_one_iff_thetaCrit_lt hα hβ θ).mpr hgt)) h
  · exact (ne_of_gt ((one_lt_r0_iff_lt_thetaCrit hα hβ θ).mpr hlt)) h
  · exact (ne_of_lt ((one_lt_r0_iff_lt_thetaCrit hα hβ θ).mp hgt)) h
  · exact (ne_of_gt ((r0_lt_one_iff_thetaCrit_lt hα hβ θ).mp hlt)) h

/-- For Santos, $R_0(\theta) < 1$ iff $\theta > \theta_{\mathrm{crit}}$. -/
theorem santos_R0_lt_one_iff (θ : ℝ) :
    sirsiBasicReproductionNumber santosMu santosAlpha θ santosBeta1 santosBeta2 < 1 ↔
      santosThetaCrit < θ := by
  obtain ⟨hμ, -, hα, -, hβ₁, hβ₂, -⟩ := santos_rates_pos
  exact santosThetaCrit_def ▸ r0_lt_one_iff_thetaCrit_lt hα (add_pos (add_pos hβ₁ hβ₂) hμ) θ

/-- For Santos, $R_0(\theta) = 1$ iff $\theta = \theta_{\mathrm{crit}}$. -/
theorem santos_R0_eq_one_iff (θ : ℝ) :
    sirsiBasicReproductionNumber santosMu santosAlpha θ santosBeta1 santosBeta2 = 1 ↔
      θ = santosThetaCrit := by
  obtain ⟨hμ, -, hα, -, hβ₁, hβ₂, -⟩ := santos_rates_pos
  exact santosThetaCrit_def ▸ r0_eq_one_iff_eq_thetaCrit hα (add_pos (add_pos hβ₁ hβ₂) hμ) θ

/-- For Santos, $1 < R_0(\theta)$ iff $\theta < \theta_{\mathrm{crit}}$. -/
theorem santos_one_lt_R0_iff (θ : ℝ) :
    1 < sirsiBasicReproductionNumber santosMu santosAlpha θ santosBeta1 santosBeta2 ↔
      θ < santosThetaCrit := by
  obtain ⟨hμ, -, hα, -, hβ₁, hβ₂, -⟩ := santos_rates_pos
  exact santosThetaCrit_def ▸ one_lt_r0_iff_lt_thetaCrit hα (add_pos (add_pos hβ₁ hβ₂) hμ) θ

/-- For Campinas, $R_0(\theta) < 1$ iff $\theta > \theta_{\mathrm{crit}}$. -/
theorem campinas_R0_lt_one_iff (θ : ℝ) :
    sirsiBasicReproductionNumber campinasMu campinasAlpha θ campinasBeta1 campinasBeta2 < 1 ↔
      campinasThetaCrit < θ := by
  obtain ⟨hμ, -, hα, -, hβ₁, hβ₂, -⟩ := campinas_rates_pos
  exact campinasThetaCrit_def ▸ r0_lt_one_iff_thetaCrit_lt hα (add_pos (add_pos hβ₁ hβ₂) hμ) θ

/-- For Campinas, $R_0(\theta) = 1$ iff $\theta = \theta_{\mathrm{crit}}$. -/
theorem campinas_R0_eq_one_iff (θ : ℝ) :
    sirsiBasicReproductionNumber campinasMu campinasAlpha θ campinasBeta1 campinasBeta2 = 1 ↔
      θ = campinasThetaCrit := by
  obtain ⟨hμ, -, hα, -, hβ₁, hβ₂, -⟩ := campinas_rates_pos
  exact campinasThetaCrit_def ▸ r0_eq_one_iff_eq_thetaCrit hα (add_pos (add_pos hβ₁ hβ₂) hμ) θ

/-- For Campinas, $1 < R_0(\theta)$ iff $\theta < \theta_{\mathrm{crit}}$. -/
theorem campinas_one_lt_R0_iff (θ : ℝ) :
    1 < sirsiBasicReproductionNumber campinasMu campinasAlpha θ campinasBeta1 campinasBeta2 ↔
      θ < campinasThetaCrit := by
  obtain ⟨hμ, -, hα, -, hβ₁, hβ₂, -⟩ := campinas_rates_pos
  exact campinasThetaCrit_def ▸ one_lt_r0_iff_lt_thetaCrit hα (add_pos (add_pos hβ₁ hβ₂) hμ) θ

/-- For São Paulo, $R_0(\theta) < 1$ iff $\theta > \theta_{\mathrm{crit}}$. -/
theorem saoPaulo_R0_lt_one_iff (θ : ℝ) :
    sirsiBasicReproductionNumber saoPauloMu saoPauloAlpha θ saoPauloBeta1 saoPauloBeta2 < 1 ↔
      saoPauloThetaCrit < θ := by
  obtain ⟨hμ, -, hα, -, hβ₁, hβ₂, -⟩ := saoPaulo_rates_pos
  exact saoPauloThetaCrit_def ▸ r0_lt_one_iff_thetaCrit_lt hα (add_pos (add_pos hβ₁ hβ₂) hμ) θ

/-- For São Paulo, $R_0(\theta) = 1$ iff $\theta = \theta_{\mathrm{crit}}$. -/
theorem saoPaulo_R0_eq_one_iff (θ : ℝ) :
    sirsiBasicReproductionNumber saoPauloMu saoPauloAlpha θ saoPauloBeta1 saoPauloBeta2 = 1 ↔
      θ = saoPauloThetaCrit := by
  obtain ⟨hμ, -, hα, -, hβ₁, hβ₂, -⟩ := saoPaulo_rates_pos
  exact saoPauloThetaCrit_def ▸ r0_eq_one_iff_eq_thetaCrit hα (add_pos (add_pos hβ₁ hβ₂) hμ) θ

/-- For São Paulo, $1 < R_0(\theta)$ iff $\theta < \theta_{\mathrm{crit}}$. -/
theorem saoPaulo_one_lt_R0_iff (θ : ℝ) :
    1 < sirsiBasicReproductionNumber saoPauloMu saoPauloAlpha θ saoPauloBeta1 saoPauloBeta2 ↔
      θ < saoPauloThetaCrit := by
  obtain ⟨hμ, -, hα, -, hβ₁, hβ₂, -⟩ := saoPaulo_rates_pos
  exact saoPauloThetaCrit_def ▸ one_lt_r0_iff_lt_thetaCrit hα (add_pos (add_pos hβ₁ hβ₂) hμ) θ

end ThresholdsAndComparisons

end Papers.arxiv_2104_07402
