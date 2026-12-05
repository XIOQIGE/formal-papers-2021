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

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# SIRSi and SIRSi-Vaccine Compartmental Dynamical Models (`arXiv:2104.07402v1`, Section 2)

This module formalizes the constant-population four-compartment $(S, I, S_{\mathrm{ick}}, R)$ and
simplex-reduced three-compartment $(s, i, s_{\mathrm{ick}})$ epidemiological models of
Cristiane M. Batistela, Diego P. F. Correa, Átila M Bueno, and José R. C. Piqueira,
*SIRSi-Vaccine dynamical model for Covid-19 pandemic* (`arXiv:2104.07402v1`), together with their
population-scaling and hyperplane-reduction equivalences, smoothness, positive simplex invariance,
and global forward existence and uniqueness on $[0, \infty)$.

## Main declarations

- **Simplex & state-space reduction**:
  `Papers.arxiv_2104_07402.sirsiReducedSimplex`,
  `Papers.arxiv_2104_07402.sirsiRecoveredCoord`,
  `Papers.arxiv_2104_07402.sirsiLiftFour`,
  `Papers.arxiv_2104_07402.sirsiProjThree`,
  `Papers.arxiv_2104_07402.sirsiReducedSimplex_subset_boxCube`,
  `Papers.arxiv_2104_07402.isClosed_sirsiReducedSimplex`,
  `Papers.arxiv_2104_07402.convex_sirsiReducedSimplex`,
  `Papers.arxiv_2104_07402.isCompact_sirsiReducedSimplex`,
  `Papers.arxiv_2104_07402.norm_le_one_of_mem_sirsiReducedSimplex`,
  `Papers.arxiv_2104_07402.sirsiLiftFour_mem_massSimplex_iff`,
  `Papers.arxiv_2104_07402.sirsiProjThree_mem_sirsiReducedSimplex_of_mem_massSimplex`,
  `Papers.arxiv_2104_07402.sirsiLiftFour_sirsiProjThree_of_sum_eq_one`.
- **Compartmental vector fields & basic reproduction number**:
  `Papers.arxiv_2104_07402.sirsiPopField`,
  `Papers.arxiv_2104_07402.sirsiNormField`,
  `Papers.arxiv_2104_07402.sirsiReducedField`,
  `Papers.arxiv_2104_07402.sirsiBasicReproductionNumber`,
  `Papers.arxiv_2104_07402.sirsiVaccineNormField`,
  `Papers.arxiv_2104_07402.sirsiVaccineReducedField`,
  `Papers.arxiv_2104_07402.sirsiVaccineNormField_zero`,
  `Papers.arxiv_2104_07402.sirsiVaccineReducedField_zero`.
- **Conservation laws, scaling/reduction bridges, invariance & global well-posedness**:
  `Papers.arxiv_2104_07402.sum_sirsiPopField`,
  `Papers.arxiv_2104_07402.sum_sirsiVaccineNormField`,
  `Papers.arxiv_2104_07402.sum_sirsiNormField`,
  `Papers.arxiv_2104_07402.sirsiPopField_smul_eq`,
  `Papers.arxiv_2104_07402.isGlobalForwardODESol_sirsiPopField_iff`,
  `Papers.arxiv_2104_07402.sirsiProjThree_sirsiVaccineNormField_sirsiLiftFour`,
  `Papers.arxiv_2104_07402.isGlobalForwardODESol_sirsiLiftFour_iff`,
  `Papers.arxiv_2104_07402.sum_sub_N_eq_mul_exp_of_isGlobalForwardODESol_sirsiPopField`,
  `Papers.arxiv_2104_07402.sum_eq_N_of_isGlobalForwardODESol_sirsiPopField`,
  `Papers.arxiv_2104_07402.sum_eq_one_of_isGlobalForwardODESol_sirsiVaccineNormField`,
  `Papers.arxiv_2104_07402.isPositivelyInvariant_sirsiVaccineReducedField`,
  `Papers.arxiv_2104_07402.isForwardInvariant_sirsiVaccineReducedField`,
  `Papers.arxiv_2104_07402.exists_unique_globalForwardODESol_sirsiVaccineReduced`,
  `Papers.arxiv_2104_07402.exists_unique_globalForwardODESol_sirsiReduced`,
  `Papers.arxiv_2104_07402.sirsiModels_wellPosedness_witness`.

## Source correspondence

- Section 2 (``, `arXiv:2104.07402v1` lines 250–466):
  - ``, ``,
    ``: `Papers.arxiv_2104_07402.sirsiReducedSimplex`,
    `Papers.arxiv_2104_07402.sirsiRecoveredCoord`,
    `Papers.arxiv_2104_07402.sirsiLiftFour`,
    `Papers.arxiv_2104_07402.sirsiProjThree`,
    `Papers.arxiv_2104_07402.sirsiLiftFour_mem_massSimplex_iff`,
    `Papers.arxiv_2104_07402.sum_sub_N_eq_mul_exp_of_isGlobalForwardODESol_sirsiPopField`,
    `Papers.arxiv_2104_07402.sum_eq_N_of_isGlobalForwardODESol_sirsiPopField`,
    `Papers.arxiv_2104_07402.sum_eq_one_of_isGlobalForwardODESol_sirsiVaccineNormField`.
  - ``: `Papers.arxiv_2104_07402.sirsiPopField`,
    `Papers.arxiv_2104_07402.sirsiPopField_smul_eq`,
    `Papers.arxiv_2104_07402.isGlobalForwardODESol_sirsiPopField_iff`.
  - ``: `Papers.arxiv_2104_07402.sirsiNormField`,
    `Papers.arxiv_2104_07402.sirsiVaccineNormField_zero`.
  - ``:
    `Papers.arxiv_2104_07402.sirsiReducedField`,
    `Papers.arxiv_2104_07402.sirsiVaccineReducedField_zero`,
    `Papers.arxiv_2104_07402.exists_unique_globalForwardODESol_sirsiReduced`.
  - ``: `Papers.arxiv_2104_07402.sirsiBasicReproductionNumber`.
  - ``:
    `Papers.arxiv_2104_07402.sirsiVaccineNormField`,
    `Papers.arxiv_2104_07402.isGlobalForwardODESol_sirsiLiftFour_iff`.
  - ``:
    `Papers.arxiv_2104_07402.sirsiVaccineReducedField`,
    `Papers.arxiv_2104_07402.isPositivelyInvariant_sirsiVaccineReducedField`,
    `Papers.arxiv_2104_07402.exists_unique_globalForwardODESol_sirsiVaccineReduced`.

## Formalization notes

None in Section 2 (in Eq. ``, line 415 writes the
left-hand derivative typographically as `\frac{dr}{dt}r(t)` for `\frac{d}{dt}r(t)`; the right-hand
side is unambiguous).
-/

public section

namespace Papers.arxiv_2104_07402

open Filter Function Metric Set Topology ODE
open scoped NNReal InnerProductSpace

private lemma contDiff_coord {n : ℕ} (j : Fin n) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) := by
  change ContDiff ℝ ⊤ (EuclideanSpace.proj (𝕜 := ℝ) j)
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

private lemma hasDerivWithinAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (i : Fin n) :
    HasDerivWithinAt (fun τ ↦ x τ i) (v i) s t := by
  change HasDerivWithinAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ x)
    (EuclideanSpace.proj (𝕜 := ℝ) i v) s t
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hx

private lemma abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ :=
  Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i

/-! ## 1. Reduced Simplex and 4D-to-3D State-Space Maps -/

section SimplexReduction

/-- The reduced three-compartment state-space simplex
`Ω = {(s, i, s_ick) ∈ ℝ₊³ | s + i + s_ick ≤ 1}` for the normalized SIRSi and SIRSi-Vaccine
models. -/
def sirsiReducedSimplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1}

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem sirsiReducedSimplex_def :
    sirsiReducedSimplex = {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1} := by rfl

@[simp, grind =] theorem mem_sirsiReducedSimplex_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ sirsiReducedSimplex ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 ≤ 1 := by rfl

/-- Every point of `Papers.arxiv_2104_07402.sirsiReducedSimplex` lies in the unit cube
`ODE.boxCube (Fin 3) 0 1`. -/
theorem sirsiReducedSimplex_subset_boxCube : sirsiReducedSimplex ⊆ boxCube (Fin 3) 0 1 := by
  rintro x ⟨hx0, hx1, hx2, hsum⟩ i
  fin_cases i
  · exact ⟨hx0, by change x 0 ≤ 1; linarith⟩
  · exact ⟨hx1, by change x 1 ≤ 1; linarith⟩
  · exact ⟨hx2, by change x 2 ≤ 1; linarith⟩

/-- `Papers.arxiv_2104_07402.sirsiReducedSimplex` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_sirsiReducedSimplex : IsClosed sirsiReducedSimplex := by
  have heq : sirsiReducedSimplex =
      ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ⁻¹' Ici 0) ∩
      (((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) ⁻¹' Ici 0) ∩
      (((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) ⁻¹' Ici 0) ∩
      ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 + x 1 + x 2) ⁻¹' Iic 1))) := by ext x; simp
  rw [heq]
  have hc0 := (contDiff_coord (0 : Fin 3)).continuous
  have hc1 := (contDiff_coord (1 : Fin 3)).continuous
  have hc2 := (contDiff_coord (2 : Fin 3)).continuous
  exact (isClosed_Ici.preimage hc0).inter ((isClosed_Ici.preimage hc1).inter
    ((isClosed_Ici.preimage hc2).inter (isClosed_Iic.preimage ((hc0.add hc1).add hc2))))

/-- `Papers.arxiv_2104_07402.sirsiReducedSimplex` is convex. -/
theorem convex_sirsiReducedSimplex : Convex ℝ sirsiReducedSimplex := by
  rintro x ⟨hx0, hx1, hx2, hxs⟩ y ⟨hy0, hy1, hy2, hys⟩ a b ha hb hab
  simp only [mem_sirsiReducedSimplex_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by positivity, by positivity, by positivity, by nlinarith⟩

/-- Every point of `Papers.arxiv_2104_07402.sirsiReducedSimplex` has Euclidean norm at most
`1`. -/
theorem norm_le_one_of_mem_sirsiReducedSimplex {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ sirsiReducedSimplex) : ‖x‖ ≤ 1 := by
  rcases hx with ⟨hx0, hx1, hx2, hsum⟩
  rw [← sq_le_sq₀ (norm_nonneg x) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith

/-- `Papers.arxiv_2104_07402.sirsiReducedSimplex` is compact in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_sirsiReducedSimplex : IsCompact sirsiReducedSimplex :=
  Metric.isCompact_of_isClosed_isBounded isClosed_sirsiReducedSimplex
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun _ hx ↦ norm_le_one_of_mem_sirsiReducedSimplex hx⟩)

/-- Normalized recovered fraction `r = 1 - s - i - s_ick` reconstructed from `x = (s, i, s_ick)`. -/
def sirsiRecoveredCoord (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 - x 0 - x 1 - x 2

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiRecoveredCoord`. -/
theorem sirsiRecoveredCoord_def (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiRecoveredCoord x = 1 - x 0 - x 1 - x 2 := by rfl

@[simp, grind =] theorem sirsiRecoveredCoord_apply (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiRecoveredCoord x = 1 - x 0 - x 1 - x 2 := by rfl

/-- Affine lift `(s, i, s_ick) ↦ (s, i, s_ick, 1 - s - i - s_ick)` into the normalized hyperplane
`s + i + s_ick + r = 1` in `EuclideanSpace ℝ (Fin 4)`. -/
def sirsiLiftFour (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, x 1, x 2, sirsiRecoveredCoord x]

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiLiftFour`. -/
theorem sirsiLiftFour_def (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiLiftFour x = WithLp.toLp 2 ![x 0, x 1, x 2, sirsiRecoveredCoord x] := by rfl

@[simp, grind =] theorem sirsiLiftFour_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiLiftFour x 0 = x 0 := by rfl
@[simp, grind =] theorem sirsiLiftFour_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiLiftFour x 1 = x 1 := by rfl
@[simp, grind =] theorem sirsiLiftFour_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiLiftFour x 2 = x 2 := by rfl
@[simp, grind =] theorem sirsiLiftFour_apply_three (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiLiftFour x 3 = 1 - x 0 - x 1 - x 2 := by rfl

/-- Continuous linear projection `(s, i, s_ick, r) ↦ (s, i, s_ick)` onto coordinates `0, 1, 2`. -/
noncomputable def sirsiProjThree : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 ↦ EuclideanSpace.proj (Fin.castSucc i))

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiProjThree`. -/
theorem sirsiProjThree_def : sirsiProjThree =
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ EuclideanSpace.proj (Fin.castSucc i)) := by rfl

@[simp, grind =] theorem sirsiProjThree_apply_zero (y : EuclideanSpace ℝ (Fin 4)) :
    sirsiProjThree y 0 = y 0 := by rfl
@[simp, grind =] theorem sirsiProjThree_apply_one (y : EuclideanSpace ℝ (Fin 4)) :
    sirsiProjThree y 1 = y 1 := by rfl
@[simp, grind =] theorem sirsiProjThree_apply_two (y : EuclideanSpace ℝ (Fin 4)) :
    sirsiProjThree y 2 = y 2 := by rfl

/-- `Papers.arxiv_2104_07402.sirsiProjThree` is a left inverse to
`Papers.arxiv_2104_07402.sirsiLiftFour`. -/
@[simp, grind =] theorem sirsiProjThree_sirsiLiftFour (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiProjThree (sirsiLiftFour x) = x := by ext i; fin_cases i <;> simp

/-- Every lifted vector `Papers.arxiv_2104_07402.sirsiLiftFour x` has coordinate sum equal to
`1`. -/
@[simp, grind =] theorem sum_sirsiLiftFour (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 4, sirsiLiftFour x i = 1 := by
  rw [Fin.sum_univ_four]
  simp only [sirsiLiftFour_apply_zero, sirsiLiftFour_apply_one, sirsiLiftFour_apply_two,
    sirsiLiftFour_apply_three]
  ring

/-- `Papers.arxiv_2104_07402.sirsiLiftFour x` lies in `ODE.massSimplex (Fin 4) 1` iff
`x ∈ Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
@[grind =] theorem sirsiLiftFour_mem_massSimplex_iff {x : EuclideanSpace ℝ (Fin 3)} :
    sirsiLiftFour x ∈ massSimplex (Fin 4) 1 ↔ x ∈ sirsiReducedSimplex := by
  rw [mem_massSimplex_iff, sum_sirsiLiftFour, and_iff_left rfl, mem_sirsiReducedSimplex_iff]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, ?_⟩, fun ⟨h0, h1, h2, hs⟩ i ↦ ?_⟩
  · have h3 := h 3; simp only [sirsiLiftFour_apply_three] at h3; linarith
  · fin_cases i <;> simp <;> linarith

/-- Projecting any point of `ODE.massSimplex (Fin 4) 1` onto its first three coordinates yields a
point of `Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem sirsiProjThree_mem_sirsiReducedSimplex_of_mem_massSimplex {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ massSimplex (Fin 4) 1) : sirsiProjThree y ∈ sirsiReducedSimplex := by
  rcases hy with ⟨hnonneg, hsum⟩
  rw [Fin.sum_univ_four] at hsum
  simp only [mem_sirsiReducedSimplex_iff, sirsiProjThree_apply_zero, sirsiProjThree_apply_one,
    sirsiProjThree_apply_two]
  exact ⟨hnonneg 0, hnonneg 1, hnonneg 2, by linarith [hnonneg 3]⟩

/-- On the hyperplane `∑ i, y i = 1`, `Papers.arxiv_2104_07402.sirsiLiftFour` is a right inverse
to `Papers.arxiv_2104_07402.sirsiProjThree`. -/
theorem sirsiLiftFour_sirsiProjThree_of_sum_eq_one {y : EuclideanSpace ℝ (Fin 4)}
    (hsum : ∑ i : Fin 4, y i = 1) : sirsiLiftFour (sirsiProjThree y) = y := by
  rw [Fin.sum_univ_four] at hsum
  ext i
  fin_cases i
  · simp
  · simp
  · simp
  · simp; linarith

end SimplexReduction

/-! ## 2. SIRSi and SIRSi-Vaccine Vector Fields and Basic Reproduction Number -/

section VectorFields

/-- Unnormalized constant-population four-compartment SIRSi vector field on
`EuclideanSpace ℝ (Fin 4)` with state `X = (S, I, S_ick, R)`. -/
noncomputable def sirsiPopField (N μ γ α θ β₁ β₂ β₃ : ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![μ * N - α * (1 - θ) / N * X 0 * X 1 - μ * X 0 + γ * X 3,
      α * (1 - θ) / N * X 0 * X 1 - (β₁ + β₂) * X 1 - μ * X 1,
      β₂ * X 1 - β₃ * X 2 - μ * X 2,
      β₁ * X 1 + β₃ * X 2 - γ * X 3 - μ * X 3]

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiPopField`. -/
theorem sirsiPopField_def (N μ γ α θ β₁ β₂ β₃ : ℝ) (X : EuclideanSpace ℝ (Fin 4)) :
    sirsiPopField N μ γ α θ β₁ β₂ β₃ X = WithLp.toLp 2
      ![μ * N - α * (1 - θ) / N * X 0 * X 1 - μ * X 0 + γ * X 3,
        α * (1 - θ) / N * X 0 * X 1 - (β₁ + β₂) * X 1 - μ * X 1,
        β₂ * X 1 - β₃ * X 2 - μ * X 2,
        β₁ * X 1 + β₃ * X 2 - γ * X 3 - μ * X 3] := by rfl

@[simp, grind =] theorem sirsiPopField_apply_zero (N μ γ α θ β₁ β₂ β₃ : ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) :
    sirsiPopField N μ γ α θ β₁ β₂ β₃ X 0 =
      μ * N - α * (1 - θ) / N * X 0 * X 1 - μ * X 0 + γ * X 3 := by rfl
@[simp, grind =] theorem sirsiPopField_apply_one (N μ γ α θ β₁ β₂ β₃ : ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) :
    sirsiPopField N μ γ α θ β₁ β₂ β₃ X 1 =
      α * (1 - θ) / N * X 0 * X 1 - (β₁ + β₂) * X 1 - μ * X 1 := by rfl
@[simp, grind =] theorem sirsiPopField_apply_two (N μ γ α θ β₁ β₂ β₃ : ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) :
    sirsiPopField N μ γ α θ β₁ β₂ β₃ X 2 = β₂ * X 1 - β₃ * X 2 - μ * X 2 := by rfl
@[simp, grind =] theorem sirsiPopField_apply_three (N μ γ α θ β₁ β₂ β₃ : ℝ)
    (X : EuclideanSpace ℝ (Fin 4)) :
    sirsiPopField N μ γ α θ β₁ β₂ β₃ X 3 = β₁ * X 1 + β₃ * X 2 - γ * X 3 - μ * X 3 := by rfl

/-- Normalized four-compartment SIRSi vector field on `EuclideanSpace ℝ (Fin 4)` with state
`x = (s, i, s_ick, r)` (without vaccination). -/
def sirsiNormField (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![μ - α * (1 - θ) * x 0 * x 1 - μ * x 0 + γ * x 3,
      α * (1 - θ) * x 0 * x 1 - (β₁ + β₂) * x 1 - μ * x 1,
      β₂ * x 1 - β₃ * x 2 - μ * x 2,
      β₁ * x 1 + β₃ * x 2 - γ * x 3 - μ * x 3]

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiNormField`. -/
theorem sirsiNormField_def (μ γ α θ β₁ β₂ β₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiNormField μ γ α θ β₁ β₂ β₃ x = WithLp.toLp 2
      ![μ - α * (1 - θ) * x 0 * x 1 - μ * x 0 + γ * x 3,
        α * (1 - θ) * x 0 * x 1 - (β₁ + β₂) * x 1 - μ * x 1,
        β₂ * x 1 - β₃ * x 2 - μ * x 2,
        β₁ * x 1 + β₃ * x 2 - γ * x 3 - μ * x 3] := by rfl

@[simp, grind =] theorem sirsiNormField_apply_zero (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiNormField μ γ α θ β₁ β₂ β₃ x 0 = μ - α * (1 - θ) * x 0 * x 1 - μ * x 0 + γ * x 3 := by rfl
@[simp, grind =] theorem sirsiNormField_apply_one (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiNormField μ γ α θ β₁ β₂ β₃ x 1 =
      α * (1 - θ) * x 0 * x 1 - (β₁ + β₂) * x 1 - μ * x 1 := by rfl
@[simp, grind =] theorem sirsiNormField_apply_two (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiNormField μ γ α θ β₁ β₂ β₃ x 2 = β₂ * x 1 - β₃ * x 2 - μ * x 2 := by rfl
@[simp, grind =] theorem sirsiNormField_apply_three (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiNormField μ γ α θ β₁ β₂ β₃ x 3 = β₁ * x 1 + β₃ * x 2 - γ * x 3 - μ * x 3 := by rfl

/-- Reduced three-compartment SIRSi vector field on `EuclideanSpace ℝ (Fin 3)` obtained by
substituting `r = 1 - s - i - s_ick` (without vaccination). -/
def sirsiReducedField (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![μ + γ - α * (1 - θ) * x 0 * x 1 - (μ + γ) * x 0 - γ * x 1 - γ * x 2,
      α * (1 - θ) * x 0 * x 1 - (β₁ + β₂ + μ) * x 1,
      β₂ * x 1 - (β₃ + μ) * x 2]

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiReducedField`. -/
theorem sirsiReducedField_def (μ γ α θ β₁ β₂ β₃ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiReducedField μ γ α θ β₁ β₂ β₃ x = WithLp.toLp 2
      ![μ + γ - α * (1 - θ) * x 0 * x 1 - (μ + γ) * x 0 - γ * x 1 - γ * x 2,
        α * (1 - θ) * x 0 * x 1 - (β₁ + β₂ + μ) * x 1,
        β₂ * x 1 - (β₃ + μ) * x 2] := by rfl

@[simp, grind =] theorem sirsiReducedField_apply_zero (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiReducedField μ γ α θ β₁ β₂ β₃ x 0 =
      μ + γ - α * (1 - θ) * x 0 * x 1 - (μ + γ) * x 0 - γ * x 1 - γ * x 2 := by rfl
@[simp, grind =] theorem sirsiReducedField_apply_one (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiReducedField μ γ α θ β₁ β₂ β₃ x 1 = α * (1 - θ) * x 0 * x 1 - (β₁ + β₂ + μ) * x 1 := by rfl
@[simp, grind =] theorem sirsiReducedField_apply_two (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiReducedField μ γ α θ β₁ β₂ β₃ x 2 = β₂ * x 1 - (β₃ + μ) * x 2 := by rfl

/-- Basic reproduction number `R₀ = α * (1 - θ) / (β₁ + β₂ + μ)` of the SIRSi model under social
distancing index `θ`. -/
noncomputable def sirsiBasicReproductionNumber (μ α θ β₁ β₂ : ℝ) : ℝ :=
  α * (1 - θ) / (β₁ + β₂ + μ)

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiBasicReproductionNumber`. -/
theorem sirsiBasicReproductionNumber_def (μ α θ β₁ β₂ : ℝ) :
    sirsiBasicReproductionNumber μ α θ β₁ β₂ = α * (1 - θ) / (β₁ + β₂ + μ) := by rfl

/-- Normalized four-compartment SIRSi-Vaccine vector field on `EuclideanSpace ℝ (Fin 4)` with
susceptible vaccination rate `ω`. -/
def sirsiVaccineNormField (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![μ - α * (1 - θ) * x 0 * x 1 - μ * x 0 + γ * x 3 - ω * x 0,
      α * (1 - θ) * x 0 * x 1 - (β₁ + β₂) * x 1 - μ * x 1,
      β₂ * x 1 - β₃ * x 2 - μ * x 2,
      β₁ * x 1 + β₃ * x 2 - γ * x 3 + ω * x 0 - μ * x 3]

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiVaccineNormField`. -/
theorem sirsiVaccineNormField_def (μ γ α θ β₁ β₂ β₃ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω x = WithLp.toLp 2
      ![μ - α * (1 - θ) * x 0 * x 1 - μ * x 0 + γ * x 3 - ω * x 0,
        α * (1 - θ) * x 0 * x 1 - (β₁ + β₂) * x 1 - μ * x 1,
        β₂ * x 1 - β₃ * x 2 - μ * x 2,
        β₁ * x 1 + β₃ * x 2 - γ * x 3 + ω * x 0 - μ * x 3] := by rfl

@[simp, grind =] theorem sirsiVaccineNormField_apply_zero (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω x 0 =
      μ - α * (1 - θ) * x 0 * x 1 - μ * x 0 + γ * x 3 - ω * x 0 := by rfl
@[simp, grind =] theorem sirsiVaccineNormField_apply_one (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω x 1 =
      α * (1 - θ) * x 0 * x 1 - (β₁ + β₂) * x 1 - μ * x 1 := by rfl
@[simp, grind =] theorem sirsiVaccineNormField_apply_two (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω x 2 = β₂ * x 1 - β₃ * x 2 - μ * x 2 := by rfl
@[simp, grind =] theorem sirsiVaccineNormField_apply_three (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω x 3 =
      β₁ * x 1 + β₃ * x 2 - γ * x 3 + ω * x 0 - μ * x 3 := by rfl

/-- Reduced three-compartment SIRSi-Vaccine vector field on `EuclideanSpace ℝ (Fin 3)` obtained by
substituting `r = 1 - s - i - s_ick` with susceptible vaccination rate `ω`. -/
def sirsiVaccineReducedField (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![μ + γ - α * (1 - θ) * x 0 * x 1 - (μ + γ + ω) * x 0 - γ * x 1 - γ * x 2,
      α * (1 - θ) * x 0 * x 1 - (β₁ + β₂ + μ) * x 1,
      β₂ * x 1 - (β₃ + μ) * x 2]

/-- Defining equality for `Papers.arxiv_2104_07402.sirsiVaccineReducedField`. -/
theorem sirsiVaccineReducedField_def (μ γ α θ β₁ β₂ β₃ ω : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x = WithLp.toLp 2
      ![μ + γ - α * (1 - θ) * x 0 * x 1 - (μ + γ + ω) * x 0 - γ * x 1 - γ * x 2,
        α * (1 - θ) * x 0 * x 1 - (β₁ + β₂ + μ) * x 1,
        β₂ * x 1 - (β₃ + μ) * x 2] := by rfl

@[simp, grind =] theorem sirsiVaccineReducedField_apply_zero (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x 0 =
      μ + γ - α * (1 - θ) * x 0 * x 1 - (μ + γ + ω) * x 0 - γ * x 1 - γ * x 2 := by rfl
@[simp, grind =] theorem sirsiVaccineReducedField_apply_one (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x 1 =
      α * (1 - θ) * x 0 * x 1 - (β₁ + β₂ + μ) * x 1 := by rfl
@[simp, grind =] theorem sirsiVaccineReducedField_apply_two (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x 2 = β₂ * x 1 - (β₃ + μ) * x 2 := by rfl

/-- At zero vaccination rate `ω = 0`, `Papers.arxiv_2104_07402.sirsiVaccineNormField` equals
`Papers.arxiv_2104_07402.sirsiNormField`. -/
@[simp, grind =] theorem sirsiVaccineNormField_zero (μ γ α θ β₁ β₂ β₃ : ℝ) :
    sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ 0 = sirsiNormField μ γ α θ β₁ β₂ β₃ := by
  ext x i; fin_cases i <;> simp

/-- At zero vaccination rate `ω = 0`, `Papers.arxiv_2104_07402.sirsiVaccineReducedField` equals
`Papers.arxiv_2104_07402.sirsiReducedField`. -/
@[simp, grind =] theorem sirsiVaccineReducedField_zero (μ γ α θ β₁ β₂ β₃ : ℝ) :
    sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ 0 = sirsiReducedField μ γ α θ β₁ β₂ β₃ := by
  ext x i; fin_cases i <;> simp

end VectorFields

/-! ## 3. Model Reductions, Smoothness, Simplex Invariance, and Global Well-Posedness -/

section ReductionsAndWellPosedness

/-- Coordinate sum identity for `Papers.arxiv_2104_07402.sirsiPopField`: total population
derivative equals `μ * (N - ∑ i, X i)` and vanishes on the hyperplane `∑ i, X i = N`. -/
theorem sum_sirsiPopField (N μ γ α θ β₁ β₂ β₃ : ℝ) (X : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, sirsiPopField N μ γ α θ β₁ β₂ β₃ X i = μ * (N - ∑ i : Fin 4, X i) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [sirsiPopField_apply_zero, sirsiPopField_apply_one, sirsiPopField_apply_two,
    sirsiPopField_apply_three]; ring

/-- Coordinate sum identity for `Papers.arxiv_2104_07402.sirsiVaccineNormField`: total
normalized mass derivative equals `μ * (1 - ∑ i, x i)` and vanishes on `∑ i, x i = 1` for every
vaccination rate `ω`. -/
theorem sum_sirsiVaccineNormField (μ γ α θ β₁ β₂ β₃ ω : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω x i = μ * (1 - ∑ i : Fin 4, x i) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [sirsiVaccineNormField_apply_zero, sirsiVaccineNormField_apply_one,
    sirsiVaccineNormField_apply_two, sirsiVaccineNormField_apply_three]; ring

/-- Coordinate sum identity for `Papers.arxiv_2104_07402.sirsiNormField`: total normalized mass
derivative equals `μ * (1 - ∑ i, x i)`. -/
theorem sum_sirsiNormField (μ γ α θ β₁ β₂ β₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, sirsiNormField μ γ α θ β₁ β₂ β₃ x i = μ * (1 - ∑ i : Fin 4, x i) := by
  simpa only [sirsiVaccineNormField_zero] using sum_sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ 0 x

/-- Population-scaling equivariance (`X = N • x`, `N ≠ 0`) relating
`Papers.arxiv_2104_07402.sirsiPopField` and `Papers.arxiv_2104_07402.sirsiNormField`. -/
theorem sirsiPopField_smul_eq {N : ℝ} (hN : N ≠ 0) (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    sirsiPopField N μ γ α θ β₁ β₂ β₃ (N • x) = N • sirsiNormField μ γ α θ β₁ β₂ β₃ x := by
  ext i
  fin_cases i <;> simp <;> field_simp [hN]

/-- Positive rescaling by `N > 0` identifies `ODE.massSimplex (Fin 4) 1` with
`ODE.massSimplex (Fin 4) N`. -/
theorem smul_mem_massSimplex_iff {N : ℝ} (hN : 0 < N) {x : EuclideanSpace ℝ (Fin 4)} :
    N • x ∈ massSimplex (Fin 4) N ↔ x ∈ massSimplex (Fin 4) 1 := by
  simp only [mem_massSimplex_iff, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  refine ⟨fun ⟨hnn, hs⟩ ↦ ⟨fun i ↦ nonneg_of_mul_nonneg_right (hnn i) hN, ?_⟩,
    fun ⟨hnn, hs⟩ ↦ ⟨fun i ↦ mul_nonneg hN.le (hnn i), by rw [hs, mul_one]⟩⟩
  exact mul_left_cancel₀ hN.ne' (hs.trans (mul_one N).symm)

/-- **Population-scaling ODE equivalence**: for `0 < N`, `t ↦ N • x t` solves
`Papers.arxiv_2104_07402.sirsiPopField N ...` on `ODE.massSimplex (Fin 4) N` with initial state
`N • x₀` if and only if `x` solves `Papers.arxiv_2104_07402.sirsiNormField ...` on
`ODE.massSimplex (Fin 4) 1` with initial state `x₀`. -/
theorem isGlobalForwardODESol_sirsiPopField_iff {N : ℝ} (hN : 0 < N) (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 4)) (x : ℝ → EuclideanSpace ℝ (Fin 4)) :
    IsGlobalForwardODESol (sirsiPopField N μ γ α θ β₁ β₂ β₃) (massSimplex (Fin 4) N)
        (N • x₀) (fun t ↦ N • x t) ↔
      IsGlobalForwardODESol (sirsiNormField μ γ α θ β₁ β₂ β₃) (massSimplex (Fin 4) 1) x₀ x := by
  constructor
  · rintro ⟨h0, hmem, hderiv⟩
    refine ⟨smul_right_injective _ hN.ne' h0,
      fun t ht ↦ (smul_mem_massSimplex_iff hN).mp (hmem t ht), fun t ht ↦ ?_⟩
    have hd : HasDerivWithinAt (fun s ↦ N⁻¹ • (N • x s))
        (N⁻¹ • sirsiPopField N μ γ α θ β₁ β₂ β₃ (N • x t)) (Ici 0) t :=
      (hderiv t ht).const_smul N⁻¹
    rw [sirsiPopField_smul_eq hN.ne', inv_smul_smul₀ hN.ne'] at hd
    exact hd.congr (fun s _ ↦ (inv_smul_smul₀ hN.ne' (x s)).symm)
      (inv_smul_smul₀ hN.ne' (x t)).symm
  · rintro ⟨h0, hmem, hderiv⟩
    refine ⟨congrArg (N • ·) h0,
      fun t ht ↦ (smul_mem_massSimplex_iff hN).mpr (hmem t ht), fun t ht ↦ ?_⟩
    rw [sirsiPopField_smul_eq hN.ne']
    exact (hderiv t ht).const_smul N

/-- Projecting `Papers.arxiv_2104_07402.sirsiVaccineNormField` along
`Papers.arxiv_2104_07402.sirsiLiftFour` recovers
`Papers.arxiv_2104_07402.sirsiVaccineReducedField` on all of `EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =] theorem sirsiProjThree_sirsiVaccineNormField_sirsiLiftFour
    (μ γ α θ β₁ β₂ β₃ ω : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiProjThree (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω (sirsiLiftFour x)) =
      sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x := by
  ext i; fin_cases i <;> simp <;> ring

/-- Projecting `Papers.arxiv_2104_07402.sirsiNormField` along
`Papers.arxiv_2104_07402.sirsiLiftFour` recovers `Papers.arxiv_2104_07402.sirsiReducedField`. -/
@[simp, grind =] theorem sirsiProjThree_sirsiNormField_sirsiLiftFour (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiProjThree (sirsiNormField μ γ α θ β₁ β₂ β₃ (sirsiLiftFour x)) =
      sirsiReducedField μ γ α θ β₁ β₂ β₃ x := by
  simpa only [sirsiVaccineNormField_zero, sirsiVaccineReducedField_zero] using
    sirsiProjThree_sirsiVaccineNormField_sirsiLiftFour μ γ α θ β₁ β₂ β₃ 0 x

private noncomputable def sirsiLiftFourLinear :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 4 ↦
      match i with
      | 0 => EuclideanSpace.proj (0 : Fin 3)
      | 1 => EuclideanSpace.proj (1 : Fin 3)
      | 2 => EuclideanSpace.proj (2 : Fin 3)
      | 3 => -(EuclideanSpace.proj (0 : Fin 3) + EuclideanSpace.proj (1 : Fin 3) +
          EuclideanSpace.proj (2 : Fin 3)))

private lemma hasFDerivAt_sirsiLiftFour (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt sirsiLiftFour sirsiLiftFourLinear x := by
  have heq : sirsiLiftFour =
      fun z : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![0, 0, 0, 1] + sirsiLiftFourLinear z := by
    ext z i
    fin_cases i
    · simp [sirsiLiftFourLinear]
    · simp [sirsiLiftFourLinear]
    · simp [sirsiLiftFourLinear]
    · simp [sirsiLiftFourLinear]; ring
  rw [heq]
  exact sirsiLiftFourLinear.hasFDerivAt.const_add _

private lemma sirsiLiftFourLinear_reducedField_eq (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    sirsiLiftFourLinear (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x) =
      sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω (sirsiLiftFour x) := by
  set r := sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω x
  ext i
  fin_cases i
  · change r 0 = _
    simp only [r, Fin.zero_eta, Fin.isValue, sirsiVaccineReducedField_apply_zero,
      sirsiVaccineNormField_apply_zero, sirsiLiftFour_apply_zero, sirsiLiftFour_apply_one,
      sirsiLiftFour_apply_three]; ring
  · change r 1 = _
    simp only [r, Fin.mk_one, Fin.isValue, sirsiVaccineReducedField_apply_one,
      sirsiVaccineNormField_apply_one, sirsiLiftFour_apply_zero, sirsiLiftFour_apply_one]; ring
  · change r 2 = _
    simp only [r, Fin.reduceFinMk, Fin.isValue, sirsiVaccineReducedField_apply_two,
      sirsiVaccineNormField_apply_two, sirsiLiftFour_apply_one, sirsiLiftFour_apply_two]; ring
  · change -(r 0 + r 1 + r 2) = _
    simp only [r, Fin.reduceFinMk, Fin.isValue, sirsiVaccineReducedField_apply_zero,
      sirsiVaccineReducedField_apply_one, sirsiVaccineReducedField_apply_two,
      sirsiVaccineNormField_apply_three, sirsiLiftFour_apply_zero, sirsiLiftFour_apply_one,
      sirsiLiftFour_apply_two, sirsiLiftFour_apply_three]; ring

private lemma isGlobalForwardODESol_sirsiLiftFour_univ_iff (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsGlobalForwardODESol (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω) univ
        (sirsiLiftFour x₀) (fun t ↦ sirsiLiftFour (x t)) ↔
      IsGlobalForwardODESol (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) univ x₀ x := by
  constructor
  · rintro ⟨h0, -, hderiv⟩
    refine ⟨by simpa using congrArg sirsiProjThree h0, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    simpa only [Function.comp_def, sirsiProjThree_sirsiLiftFour,
      sirsiProjThree_sirsiVaccineNormField_sirsiLiftFour] using
      sirsiProjThree.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
  · rintro ⟨h0, -, hderiv⟩
    refine ⟨congrArg sirsiLiftFour h0, fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    rw [← sirsiLiftFourLinear_reducedField_eq]
    exact (hasFDerivAt_sirsiLiftFour (x t)).comp_hasDerivWithinAt t (hderiv t ht)

/-- **4D-to-3D simplex ODE reduction equivalence**: `t ↦ sirsiLiftFour (x t)` solves
`Papers.arxiv_2104_07402.sirsiVaccineNormField` on `ODE.massSimplex (Fin 4) 1` starting at
`sirsiLiftFour x₀` if and only if `x` solves
`Papers.arxiv_2104_07402.sirsiVaccineReducedField` on
`Papers.arxiv_2104_07402.sirsiReducedSimplex` starting at `x₀`. -/
theorem isGlobalForwardODESol_sirsiLiftFour_iff (μ γ α θ β₁ β₂ β₃ ω : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsGlobalForwardODESol (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω) (massSimplex (Fin 4) 1)
        (sirsiLiftFour x₀) (fun t ↦ sirsiLiftFour (x t)) ↔
      IsGlobalForwardODESol (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        sirsiReducedSimplex x₀ x := by
  constructor
  · intro hy
    have hx := (isGlobalForwardODESol_sirsiLiftFour_univ_iff μ γ α θ β₁ β₂ β₃ ω x₀ x).mp
      (hy.mono_domain (subset_univ _))
    exact ⟨hx.apply_zero, fun t ht ↦ sirsiLiftFour_mem_massSimplex_iff.mp (hy.mem_domain ht),
      hx.2.2⟩
  · intro hx
    have hy := (isGlobalForwardODESol_sirsiLiftFour_univ_iff μ γ α θ β₁ β₂ β₃ ω x₀ x).mpr
      (hx.mono_domain (subset_univ _))
    exact ⟨hy.apply_zero, fun t ht ↦ sirsiLiftFour_mem_massSimplex_iff.mpr (hx.mem_domain ht),
      hy.2.2⟩

/-- Zero-vaccination specialization of
`Papers.arxiv_2104_07402.isGlobalForwardODESol_sirsiLiftFour_iff` between
`Papers.arxiv_2104_07402.sirsiNormField` and `Papers.arxiv_2104_07402.sirsiReducedField`. -/
theorem isGlobalForwardODESol_sirsiLiftFour_sirsiNormField_iff (μ γ α θ β₁ β₂ β₃ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsGlobalForwardODESol (sirsiNormField μ γ α θ β₁ β₂ β₃) (massSimplex (Fin 4) 1)
        (sirsiLiftFour x₀) (fun t ↦ sirsiLiftFour (x t)) ↔
      IsGlobalForwardODESol (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex x₀ x := by
  simpa only [sirsiVaccineNormField_zero, sirsiVaccineReducedField_zero] using
    isGlobalForwardODESol_sirsiLiftFour_iff μ γ α θ β₁ β₂ β₃ 0 x₀ x

/-- Every global forward trajectory of `Papers.arxiv_2104_07402.sirsiVaccineNormField` in
`ODE.massSimplex (Fin 4) 1` projects via `Papers.arxiv_2104_07402.sirsiProjThree` to a global
forward trajectory of `Papers.arxiv_2104_07402.sirsiVaccineReducedField` in
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem isGlobalForwardODESol_sirsiProjThree_of_sirsiVaccineNormField
    {μ γ α θ β₁ β₂ β₃ ω : ℝ} {y₀ : EuclideanSpace ℝ (Fin 4)}
    {y : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hy : IsGlobalForwardODESol (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω)
      (massSimplex (Fin 4) 1) y₀ y) :
    IsGlobalForwardODESol (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
      sirsiReducedSimplex (sirsiProjThree y₀) (fun t ↦ sirsiProjThree (y t)) := by
  refine (isGlobalForwardODESol_sirsiLiftFour_iff μ γ α θ β₁ β₂ β₃ ω
    (sirsiProjThree y₀) (fun t ↦ sirsiProjThree (y t))).mp ?_
  have hy₀_mem : y₀ ∈ massSimplex (Fin 4) 1 := hy.apply_zero ▸ hy.mem_domain le_rfl
  rw [sirsiLiftFour_sirsiProjThree_of_sum_eq_one hy₀_mem.2]
  exact hy.congr fun t ht ↦ sirsiLiftFour_sirsiProjThree_of_sum_eq_one (hy.mem_domain ht).2

/-- **Exact total-population evolution for `Papers.arxiv_2104_07402.sirsiPopField`**: along any
global forward trajectory `X` on `Ω`,
`(∑ i, X t i) - N = ((∑ i, X₀ i) - N) * Real.exp (-μ * t)` for all `t ≥ 0`. -/
theorem sum_sub_N_eq_mul_exp_of_isGlobalForwardODESol_sirsiPopField
    {N μ γ α θ β₁ β₂ β₃ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    {X₀ : EuclideanSpace ℝ (Fin 4)} {X : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hX : IsGlobalForwardODESol (sirsiPopField N μ γ α θ β₁ β₂ β₃) Ω X₀ X) :
    ∀ t ≥ 0, (∑ i : Fin 4, X t i) - N = ((∑ i : Fin 4, X₀ i) - N) * Real.exp (-μ * t) := by
  have hd : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ (∑ i : Fin 4, X s i) - N)
      (-μ * ((∑ i : Fin 4, X t i) - N)) (Ici 0) t := fun t ht ↦ by
    have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin 4, X s i)
        (∑ i : Fin 4, sirsiPopField N μ γ α θ β₁ β₂ β₃ (X t) i) (Ici 0) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ hasDerivWithinAt_coord (hX.hasDerivWithinAt ht) i
    refine (hsum.sub_const N).congr_deriv ?_
    rw [sum_sirsiPopField]; ring
  intro t ht
  simpa only [hX.apply_zero] using eq_mul_exp_of_hasDerivWithinAt_mul hd t ht

/-- **Total-population conservation for `Papers.arxiv_2104_07402.sirsiPopField`**: any global
forward trajectory `X` starting on the hyperplane `∑ i, X₀ i = N` satisfies `∑ i, X t i = N` for
all `t ≥ 0`. -/
theorem sum_eq_N_of_isGlobalForwardODESol_sirsiPopField
    {N μ γ α θ β₁ β₂ β₃ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    {X₀ : EuclideanSpace ℝ (Fin 4)} {X : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hX : IsGlobalForwardODESol (sirsiPopField N μ γ α θ β₁ β₂ β₃) Ω X₀ X)
    (hsum₀ : ∑ i : Fin 4, X₀ i = N) :
    ∀ t ≥ 0, ∑ i : Fin 4, X t i = N := fun t ht ↦ by
  have h := sum_sub_N_eq_mul_exp_of_isGlobalForwardODESol_sirsiPopField hX t ht
  rwa [hsum₀, sub_self, zero_mul, sub_eq_zero] at h

/-- **Exact total-mass evolution for `Papers.arxiv_2104_07402.sirsiVaccineNormField`**: along any
global forward trajectory on `Ω`, `(∑ i, x t i) - 1 = ((∑ i, x₀ i) - 1) * exp (-μ * t)` for all
`t ≥ 0`. -/
theorem sum_sub_one_eq_mul_exp_of_isGlobalForwardODESol_sirsiVaccineNormField
    {μ γ α θ β₁ β₂ β₃ ω : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    {x₀ : EuclideanSpace ℝ (Fin 4)} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGlobalForwardODESol (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω) Ω x₀ x) :
    ∀ t ≥ 0, (∑ i : Fin 4, x t i) - 1 = ((∑ i : Fin 4, x₀ i) - 1) * Real.exp (-μ * t) := by
  have hd : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ (∑ i : Fin 4, x s i) - 1)
      (-μ * ((∑ i : Fin 4, x t i) - 1)) (Ici 0) t := fun t ht ↦ by
    have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin 4, x s i)
        (∑ i : Fin 4, sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω (x t) i) (Ici 0) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ hasDerivWithinAt_coord (hx.hasDerivWithinAt ht) i
    refine (hsum.sub_const 1).congr_deriv ?_
    rw [sum_sirsiVaccineNormField]; ring
  intro t ht
  simpa only [hx.apply_zero] using eq_mul_exp_of_hasDerivWithinAt_mul hd t ht

/-- **Hyperplane conservation for `Papers.arxiv_2104_07402.sirsiVaccineNormField`**: any global
forward trajectory starting on the normalized hyperplane `∑ i, x₀ i = 1` satisfies
`∑ i, x t i = 1` for all `t ≥ 0`. -/
theorem sum_eq_one_of_isGlobalForwardODESol_sirsiVaccineNormField
    {μ γ α θ β₁ β₂ β₃ ω : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 4))}
    {x₀ : EuclideanSpace ℝ (Fin 4)} {x : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGlobalForwardODESol (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω) Ω x₀ x)
    (hsum₀ : ∑ i : Fin 4, x₀ i = 1) :
    ∀ t ≥ 0, ∑ i : Fin 4, x t i = 1 := fun t ht ↦ by
  have h := sum_sub_one_eq_mul_exp_of_isGlobalForwardODESol_sirsiVaccineNormField hx t ht
  rwa [hsum₀, sub_self, zero_mul, sub_eq_zero] at h

/-! ### Smoothness and Local Lipschitz Regularity -/

private lemma locallyLipschitz_of_contDiff_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} (hf : ContDiff ℝ ⊤ f) : LocallyLipschitz f := fun x ↦ by
  have hc1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨K, U, hU, hK⟩ := hc1.contDiffAt.exists_lipschitzOnWith
  exact ⟨K, U, hU, hK⟩

private lemma contDiff_of_coord {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcoord : ∀ i : Fin n, ContDiff ℝ ⊤ (fun x ↦ f x i)) : ContDiff ℝ ⊤ f := by
  have heq : f = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘ fun x i ↦ f x i := by ext x i; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcoord)

/-- `Papers.arxiv_2104_07402.sirsiPopField` is smooth (`C^∞`). -/
theorem contDiff_sirsiPopField (N μ γ α θ β₁ β₂ β₃ : ℝ) :
    ContDiff ℝ ⊤ (sirsiPopField N μ γ α θ β₁ β₂ β₃) := by
  refine contDiff_of_coord fun i ↦ ?_
  have hp := contDiff_coord (n := 4)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sirsiPopField_apply_zero]; fun_prop
  · simp only [Fin.mk_one, Fin.isValue, sirsiPopField_apply_one]; fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, sirsiPopField_apply_two]; fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, sirsiPopField_apply_three]; fun_prop

/-- `Papers.arxiv_2104_07402.sirsiPopField` is locally Lipschitz on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem locallyLipschitz_sirsiPopField (N μ γ α θ β₁ β₂ β₃ : ℝ) :
    LocallyLipschitz (sirsiPopField N μ γ α θ β₁ β₂ β₃) :=
  locallyLipschitz_of_contDiff_top (contDiff_sirsiPopField N μ γ α θ β₁ β₂ β₃)

/-- `Papers.arxiv_2104_07402.sirsiVaccineNormField` is smooth (`C^∞`). -/
theorem contDiff_sirsiVaccineNormField (μ γ α θ β₁ β₂ β₃ ω : ℝ) :
    ContDiff ℝ ⊤ (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω) := by
  refine contDiff_of_coord fun i ↦ ?_
  have hp := contDiff_coord (n := 4)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sirsiVaccineNormField_apply_zero]; fun_prop
  · simp only [Fin.mk_one, Fin.isValue, sirsiVaccineNormField_apply_one]; fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, sirsiVaccineNormField_apply_two]; fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, sirsiVaccineNormField_apply_three]; fun_prop

/-- `Papers.arxiv_2104_07402.sirsiVaccineNormField` is locally Lipschitz on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem locallyLipschitz_sirsiVaccineNormField (μ γ α θ β₁ β₂ β₃ ω : ℝ) :
    LocallyLipschitz (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω) :=
  locallyLipschitz_of_contDiff_top (contDiff_sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω)

/-- `Papers.arxiv_2104_07402.sirsiNormField` is smooth (`C^∞`). -/
theorem contDiff_sirsiNormField (μ γ α θ β₁ β₂ β₃ : ℝ) :
    ContDiff ℝ ⊤ (sirsiNormField μ γ α θ β₁ β₂ β₃) :=
  sirsiVaccineNormField_zero μ γ α θ β₁ β₂ β₃ ▸
    contDiff_sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ 0

/-- `Papers.arxiv_2104_07402.sirsiNormField` is locally Lipschitz on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem locallyLipschitz_sirsiNormField (μ γ α θ β₁ β₂ β₃ : ℝ) :
    LocallyLipschitz (sirsiNormField μ γ α θ β₁ β₂ β₃) :=
  locallyLipschitz_of_contDiff_top (contDiff_sirsiNormField μ γ α θ β₁ β₂ β₃)

/-- `Papers.arxiv_2104_07402.sirsiVaccineReducedField` is smooth (`C^∞`). -/
theorem contDiff_sirsiVaccineReducedField (μ γ α θ β₁ β₂ β₃ ω : ℝ) :
    ContDiff ℝ ⊤ (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) := by
  refine contDiff_of_coord fun i ↦ ?_
  have hp := contDiff_coord (n := 3)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sirsiVaccineReducedField_apply_zero]; fun_prop
  · simp only [Fin.mk_one, Fin.isValue, sirsiVaccineReducedField_apply_one]; fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue, sirsiVaccineReducedField_apply_two]; fun_prop

/-- `Papers.arxiv_2104_07402.sirsiVaccineReducedField` is locally Lipschitz on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem locallyLipschitz_sirsiVaccineReducedField (μ γ α θ β₁ β₂ β₃ ω : ℝ) :
    LocallyLipschitz (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) :=
  locallyLipschitz_of_contDiff_top (contDiff_sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)

/-- `Papers.arxiv_2104_07402.sirsiReducedField` is smooth (`C^∞`). -/
theorem contDiff_sirsiReducedField (μ γ α θ β₁ β₂ β₃ : ℝ) :
    ContDiff ℝ ⊤ (sirsiReducedField μ γ α θ β₁ β₂ β₃) :=
  sirsiVaccineReducedField_zero μ γ α θ β₁ β₂ β₃ ▸
    contDiff_sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ 0

/-- `Papers.arxiv_2104_07402.sirsiReducedField` is locally Lipschitz on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem locallyLipschitz_sirsiReducedField (μ γ α θ β₁ β₂ β₃ : ℝ) :
    LocallyLipschitz (sirsiReducedField μ γ α θ β₁ β₂ β₃) :=
  locallyLipschitz_of_contDiff_top (contDiff_sirsiReducedField μ γ α θ β₁ β₂ β₃)

/-! ### Simplex Invariance and Global Forward Well-Posedness -/

private lemma sirsiVaccineNormField_inward {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ nonnegOrthant (Fin 4)) (i : Fin 4) (hyi : y i = 0) :
    0 ≤ sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω y i := by
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3
  fin_cases i
  · have h0 : y 0 = 0 := hyi
    simp only [Fin.zero_eta, Fin.isValue, sirsiVaccineNormField_apply_zero, h0]; nlinarith
  · have h1 : y 1 = 0 := hyi
    simp only [Fin.mk_one, Fin.isValue, sirsiVaccineNormField_apply_one, h1]; nlinarith
  · have h2 : y 2 = 0 := hyi
    simp only [Fin.reduceFinMk, Fin.isValue, sirsiVaccineNormField_apply_two, h2]; nlinarith
  · have h3 : y 3 = 0 := hyi
    simp only [Fin.reduceFinMk, Fin.isValue, sirsiVaccineNormField_apply_three, h3]; nlinarith

private lemma isCompact_boxCube_fin (n : ℕ) (l u : ℝ) : IsCompact (boxCube (Fin n) l u) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_boxCube (Fin n) l u) ?_
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt n * max |l| |u|, fun x hx ↦ ?_⟩
  have hM : 0 ≤ max |l| |u| := le_max_of_le_left (abs_nonneg l)
  rw [← sq_le_sq₀ (norm_nonneg x) (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    EuclideanSpace.real_norm_sq_eq]
  have hle : ∀ i : Fin n, x i ^ 2 ≤ (max |l| |u|) ^ 2 := fun i ↦ by
    rw [← sq_abs (x i)]
    refine sq_le_sq₀ (abs_nonneg _) hM |>.mpr (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [(hx i).1, neg_abs_le l, le_max_left |l| |u|]
    · linarith [(hx i).2, le_abs_self u, le_max_right |l| |u|]
  calc ∑ i : Fin n, x i ^ 2 ≤ ∑ _i : Fin n, (max |l| |u|) ^ 2 := Finset.sum_le_sum fun i _ ↦ hle i
    _ = n * (max |l| |u|) ^ 2 := by simp

private lemma localSol_mem_massSimplex_sirsiVaccineNormField
    {μ γ α θ β₁ β₂ β₃ ω T : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω)
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : y₀ ∈ massSimplex (Fin 4) 1)
    {y : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hy : IsLocalForwardODESol (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω) univ y₀ T y) :
    ∀ t ∈ Icc 0 T, y t ∈ massSimplex (Fin 4) 1 := by
  rcases hy.nonneg.eq_or_lt with rfl | hT_pos
  · intro t ht; rw [le_antisymm ht.2 ht.1, hy.apply_zero]; exact hy₀
  · let v := sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (isCompact_Icc.image_of_continuousOn hy.continuousOn).isBounded
    let R : ℝ := max 1 B
    have hR_pos : 0 < R := lt_max_of_lt_left zero_lt_one
    have hR_le : -R ≤ R := by linarith
    have hy_box : ∀ t ∈ Icc 0 T, y t ∈ boxCube (Fin 4) (-R) R := fun t ht i ↦ by
      have hb := (abs_coord_le_norm (y t) i).trans
        ((hB (y t) ⟨t, ht, rfl⟩).trans (le_max_right 1 B))
      exact ⟨(abs_le.mp hb).1, (abs_le.mp hb).2⟩
    obtain ⟨L, hL⟩ :=
      (locallyLipschitz_sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω).locallyLipschitzOn
        |>.exists_lipschitzOnWith_of_compact (isCompact_boxCube_fin 4 (-R) R)
    let vClamp : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun z ↦ v (clampCube hR_le z)
    have hvClamp_lip : ∀ u z, ‖vClamp u - vClamp z‖ ≤ (L : ℝ) * ‖u - z‖ := fun u z ↦ by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (hL.dist_le_mul _ (clampCube_mem_boxCube hR_le u) _
        (clampCube_mem_boxCube hR_le z)).trans <| mul_le_mul_of_nonneg_left
          (by simpa only [NNReal.coe_one, one_mul] using
            (lipschitzWith_one_clampCube hR_le).dist_le_mul u z) L.2
    have hy_dIoo : ∀ t ∈ Ioo 0 T, HasDerivAt y (vClamp (y t)) t := fun t ht ↦ by
      dsimp only [vClamp]
      rw [clampCube_eq_self hR_le (hy_box t (Ioo_subset_Icc_self ht))]
      exact hy.hasDerivAt ht
    have hy_orth : ∀ t ∈ Icc 0 T, y t ∈ nonnegOrthant (Fin 4) :=
      mem_nonnegOrthant_of_inward (v := fun _ ↦ vClamp) hy.continuousOn hy_dIoo
        (hy.apply_zero ▸ hy₀.1) (fun _ _ ↦ hvClamp_lip) (fun _ _ z hz i hzi ↦ by
          have hz_nn : clampCube hR_le z ∈ nonnegOrthant (Fin 4) := fun j ↦ by
            rw [clampCube_apply, Set.coe_projIcc]
            exact (le_min hR_pos.le (hz j)).trans (le_max_right _ _)
          have hzi_0 : clampCube hR_le z i = 0 := by
            rw [clampCube_apply, hzi, Set.projIcc_of_mem hR_le ⟨by linarith, hR_pos.le⟩]
          exact sirsiVaccineNormField_inward hμ hγ hβ₁ hβ₂ hβ₃ hω hz_nn i hzi_0)
    let g : ℝ → ℝ := fun t ↦ (∑ i : Fin 4, y t i) - 1
    have hg_cont : ContinuousOn g (Icc 0 T) := by
      have hc (i : Fin 4) : ContinuousOn (fun t ↦ y t i) (Icc 0 T) :=
        (contDiff_coord i).continuous.comp_continuousOn hy.continuousOn
      change ContinuousOn (fun t ↦ (∑ i : Fin 4, y t i) - 1) (Icc 0 T); fun_prop
    have hg_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt g (-μ * g t) (Ici t) t := fun t ht ↦ by
      have hs : HasDerivWithinAt (fun s ↦ ∑ i : Fin 4, y s i) (∑ i : Fin 4, v (y t) i)
          (Ici t) t :=
        HasDerivWithinAt.fun_sum fun i _ ↦ hasDerivWithinAt_coord (hy.hasDerivWithinAt_Ici ht) i
      refine (hs.sub_const 1).congr_deriv ?_
      dsimp only [v, g]; rw [sum_sirsiVaccineNormField]; ring
    have hg0 : g 0 = 0 := by simp [g, hy.apply_zero, hy₀.2]
    intro t ht
    have hle1 := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := μ) hg_cont hg_deriv
      (fun _ _ ↦ le_rfl) ht
    have hle2 := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -g s)
      (V' := fun s ↦ -(-μ * g s)) (lam := μ) hg_cont.neg (fun s hs ↦ (hg_deriv s hs).neg)
      (fun s _ ↦ by linarith) ht
    rw [hg0, zero_mul] at hle1; simp only [hg0, neg_zero, zero_mul] at hle2
    exact ⟨hy_orth t ht, sub_eq_zero.mp (le_antisymm hle1 (by linarith))⟩

/-- **Global forward existence and uniqueness on `ODE.massSimplex (Fin 4) 1` for
`Papers.arxiv_2104_07402.sirsiVaccineNormField`**. -/
theorem exists_unique_globalForwardODESol_sirsiVaccineNorm
    {μ γ : ℝ} (α θ : ℝ) {β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω)
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : y₀ ∈ massSimplex (Fin 4) 1) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 4),
      IsGlobalForwardODESol (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω)
        (massSimplex (Fin 4) 1) y₀ y ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 4),
        IsGlobalForwardODESol (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω) univ y₀ z →
          EqOn z y (Ici 0) := by
  obtain ⟨y, hy_univ, hy_mem, huniq⟩ := existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitz_sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω).locallyLipschitzOn
    (isCompact_massSimplex (Fin 4) 1) (subset_univ _) hy₀
    (fun _ _ _ hy ↦ localSol_mem_massSimplex_sirsiVaccineNormField hμ hγ hβ₁ hβ₂ hβ₃ hω hy₀ hy)
  exact ⟨y, ⟨hy_univ.apply_zero, hy_mem, hy_univ.2.2⟩, huniq⟩

/-- **Global forward existence and uniqueness on `ODE.massSimplex (Fin 4) 1` for
`Papers.arxiv_2104_07402.sirsiNormField`** (`ω = 0`). -/
theorem exists_unique_globalForwardODESol_sirsiNorm
    {μ γ : ℝ} (α θ : ℝ) {β₁ β₂ β₃ : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    {y₀ : EuclideanSpace ℝ (Fin 4)} (hy₀ : y₀ ∈ massSimplex (Fin 4) 1) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 4),
      IsGlobalForwardODESol (sirsiNormField μ γ α θ β₁ β₂ β₃) (massSimplex (Fin 4) 1) y₀ y ∧
      ∀ z : ℝ → EuclideanSpace ℝ (Fin 4),
        IsGlobalForwardODESol (sirsiNormField μ γ α θ β₁ β₂ β₃) univ y₀ z →
          EqOn z y (Ici 0) := by
  simpa only [sirsiVaccineNormField_zero] using
    exists_unique_globalForwardODESol_sirsiVaccineNorm α θ hμ hγ hβ₁ hβ₂ hβ₃ le_rfl hy₀

/-- **Global forward existence and uniqueness on `ODE.massSimplex (Fin 4) N` (`0 < N`) for
`Papers.arxiv_2104_07402.sirsiPopField`**. -/
theorem exists_unique_globalForwardODESol_sirsiPop
    {N μ γ : ℝ} (α θ : ℝ) {β₁ β₂ β₃ : ℝ}
    (hN : 0 < N) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    {X₀ : EuclideanSpace ℝ (Fin 4)} (hX₀ : X₀ ∈ massSimplex (Fin 4) N) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 4),
      IsGlobalForwardODESol (sirsiPopField N μ γ α θ β₁ β₂ β₃) (massSimplex (Fin 4) N) X₀ X ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 4),
        IsGlobalForwardODESol (sirsiPopField N μ γ α θ β₁ β₂ β₃) univ X₀ Y →
          EqOn Y X (Ici 0) := by
  have hy₀ : N⁻¹ • X₀ ∈ massSimplex (Fin 4) 1 :=
    (smul_mem_massSimplex_iff hN).mp (by rwa [smul_inv_smul₀ hN.ne'])
  obtain ⟨y, hy, _⟩ := exists_unique_globalForwardODESol_sirsiNorm α θ hμ hγ hβ₁ hβ₂ hβ₃ hy₀
  have hX : IsGlobalForwardODESol (sirsiPopField N μ γ α θ β₁ β₂ β₃) (massSimplex (Fin 4) N)
      X₀ (fun t ↦ N • y t) := by
    simpa only [smul_inv_smul₀ hN.ne'] using
      (isGlobalForwardODESol_sirsiPopField_iff hN μ γ α θ β₁ β₂ β₃ (N⁻¹ • X₀) y).mpr hy
  refine ⟨fun t ↦ N • y t, hX, fun Y hY ↦ eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitz_sirsiPopField N μ γ α θ β₁ β₂ β₃).locallyLipschitzOn hY
    (hX.mono_domain (subset_univ _))⟩

/-- **Positive invariance of `ODE.massSimplex (Fin 4) 1` for
`Papers.arxiv_2104_07402.sirsiVaccineNormField`**. -/
theorem isPositivelyInvariant_sirsiVaccineNormField {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω) :
    IsPositivelyInvariant (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω) (massSimplex (Fin 4) 1) := by
  intro y hy hy0 t ht
  exact localSol_mem_massSimplex_sirsiVaccineNormField (y := y) hμ hγ hβ₁ hβ₂ hβ₃ hω hy0
    (hy.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- **Forward invariance of `ODE.massSimplex (Fin 4) 1` for
`Papers.arxiv_2104_07402.sirsiVaccineNormField`**. -/
theorem isForwardInvariant_sirsiVaccineNormField {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω) :
    IsForwardInvariant (sirsiVaccineNormField μ γ α θ β₁ β₂ β₃ ω) (massSimplex (Fin 4) 1) := by
  intro y₀ hy₀ y hy t ht
  have h0 : y 0 = y₀ := hy.apply_zero
  subst h0
  exact isPositivelyInvariant_sirsiVaccineNormField hμ hγ hβ₁ hβ₂ hβ₃ hω y hy hy₀ t ht

/-- **Positive invariance of `ODE.massSimplex (Fin 4) 1` for
`Papers.arxiv_2104_07402.sirsiNormField`**. -/
theorem isPositivelyInvariant_sirsiNormField {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    IsPositivelyInvariant (sirsiNormField μ γ α θ β₁ β₂ β₃) (massSimplex (Fin 4) 1) :=
  sirsiVaccineNormField_zero μ γ α θ β₁ β₂ β₃ ▸
    isPositivelyInvariant_sirsiVaccineNormField hμ hγ hβ₁ hβ₂ hβ₃ le_rfl

/-- **Forward invariance of `ODE.massSimplex (Fin 4) 1` for
`Papers.arxiv_2104_07402.sirsiNormField`**. -/
theorem isForwardInvariant_sirsiNormField {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    IsForwardInvariant (sirsiNormField μ γ α θ β₁ β₂ β₃) (massSimplex (Fin 4) 1) :=
  sirsiVaccineNormField_zero μ γ α θ β₁ β₂ β₃ ▸
    isForwardInvariant_sirsiVaccineNormField hμ hγ hβ₁ hβ₂ hβ₃ le_rfl

/-- **Positive invariance of `ODE.massSimplex (Fin 4) N` (`0 < N`) for
`Papers.arxiv_2104_07402.sirsiPopField`**. -/
theorem isPositivelyInvariant_sirsiPopField {N μ γ α θ β₁ β₂ β₃ : ℝ}
    (hN : 0 < N) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    IsPositivelyInvariant (sirsiPopField N μ γ α θ β₁ β₂ β₃) (massSimplex (Fin 4) N) := by
  intro X hX hX0 t ht
  obtain ⟨Z, hZ, huniq⟩ := exists_unique_globalForwardODESol_sirsiPop α θ hN hμ hγ hβ₁ hβ₂ hβ₃ hX0
  rw [huniq X hX ht]
  exact hZ.mem_domain ht

/-- **Forward invariance of `ODE.massSimplex (Fin 4) N` (`0 < N`) for
`Papers.arxiv_2104_07402.sirsiPopField`**. -/
theorem isForwardInvariant_sirsiPopField {N μ γ α θ β₁ β₂ β₃ : ℝ}
    (hN : 0 < N) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    IsForwardInvariant (sirsiPopField N μ γ α θ β₁ β₂ β₃) (massSimplex (Fin 4) N) := by
  intro X₀ hX₀ X hX t ht
  have h0 : X 0 = X₀ := hX.apply_zero
  subst h0
  exact isPositivelyInvariant_sirsiPopField hN hμ hγ hβ₁ hβ₂ hβ₃ X hX hX₀ t ht

/-- **Positive invariance of `Papers.arxiv_2104_07402.sirsiReducedSimplex` for
`Papers.arxiv_2104_07402.sirsiVaccineReducedField`**. -/
theorem isPositivelyInvariant_sirsiVaccineReducedField {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω) :
    IsPositivelyInvariant (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex := by
  intro x hx hx0 t ht
  have hy := (isGlobalForwardODESol_sirsiLiftFour_univ_iff μ γ α θ β₁ β₂ β₃ ω (x 0) x).mpr hx
  exact sirsiLiftFour_mem_massSimplex_iff.mp
    (isPositivelyInvariant_sirsiVaccineNormField hμ hγ hβ₁ hβ₂ hβ₃ hω
      (fun s ↦ sirsiLiftFour (x s)) hy (sirsiLiftFour_mem_massSimplex_iff.mpr hx0) t ht)

/-- **Forward invariance of `Papers.arxiv_2104_07402.sirsiReducedSimplex` for
`Papers.arxiv_2104_07402.sirsiVaccineReducedField`**. -/
theorem isForwardInvariant_sirsiVaccineReducedField {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω) :
    IsForwardInvariant (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex := by
  intro x₀ hx₀ x hx t ht
  have h0 : x 0 = x₀ := hx.apply_zero
  subst h0
  exact isPositivelyInvariant_sirsiVaccineReducedField hμ hγ hβ₁ hβ₂ hβ₃ hω x hx hx₀ t ht

/-- **Positive invariance of `Papers.arxiv_2104_07402.sirsiReducedSimplex` for
`Papers.arxiv_2104_07402.sirsiReducedField`** (`ω = 0`). -/
theorem isPositivelyInvariant_sirsiReducedField {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    IsPositivelyInvariant (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex :=
  sirsiVaccineReducedField_zero μ γ α θ β₁ β₂ β₃ ▸
    isPositivelyInvariant_sirsiVaccineReducedField hμ hγ hβ₁ hβ₂ hβ₃ le_rfl

/-- **Forward invariance of `Papers.arxiv_2104_07402.sirsiReducedSimplex` for
`Papers.arxiv_2104_07402.sirsiReducedField`** (`ω = 0`). -/
theorem isForwardInvariant_sirsiReducedField {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) :
    IsForwardInvariant (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex :=
  sirsiVaccineReducedField_zero μ γ α θ β₁ β₂ β₃ ▸
    isForwardInvariant_sirsiVaccineReducedField hμ hγ hβ₁ hβ₂ hβ₃ le_rfl

/-- **Global forward existence and uniqueness on `Papers.arxiv_2104_07402.sirsiReducedSimplex`
for `Papers.arxiv_2104_07402.sirsiVaccineReducedField`**: every initial state
`x₀ ∈ Papers.arxiv_2104_07402.sirsiReducedSimplex` admits a global forward trajectory on `[0, ∞)`
staying in `Papers.arxiv_2104_07402.sirsiReducedSimplex`, unique among all global forward
trajectories in `EuclideanSpace ℝ (Fin 3)`. -/
theorem exists_unique_globalForwardODESol_sirsiVaccineReduced
    {μ γ : ℝ} (α θ : ℝ) {β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ sirsiReducedSimplex) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsGlobalForwardODESol (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        sirsiReducedSimplex x₀ x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGlobalForwardODESol (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) univ x₀ y →
          EqOn y x (Ici 0) := by
  obtain ⟨z, hz, _⟩ := exists_unique_globalForwardODESol_sirsiVaccineNorm α θ
    hμ hγ hβ₁ hβ₂ hβ₃ hω (sirsiLiftFour_mem_massSimplex_iff.mpr hx₀)
  have hx : IsGlobalForwardODESol (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
      sirsiReducedSimplex x₀ (fun t ↦ sirsiProjThree (z t)) := by
    simpa only [sirsiProjThree_sirsiLiftFour] using
      isGlobalForwardODESol_sirsiProjThree_of_sirsiVaccineNormField hz
  refine ⟨fun t ↦ sirsiProjThree (z t), hx, fun y hy ↦ eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitz_sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω).locallyLipschitzOn hy
    (hx.mono_domain (subset_univ _))⟩

/-- **Global forward existence and uniqueness on `Papers.arxiv_2104_07402.sirsiReducedSimplex`
for `Papers.arxiv_2104_07402.sirsiReducedField`** (`ω = 0`). -/
theorem exists_unique_globalForwardODESol_sirsiReduced
    {μ γ : ℝ} (α θ : ℝ) {β₁ β₂ β₃ : ℝ}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ sirsiReducedSimplex) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      IsGlobalForwardODESol (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex x₀ x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGlobalForwardODESol (sirsiReducedField μ γ α θ β₁ β₂ β₃) univ x₀ y →
          EqOn y x (Ici 0) := by
  simpa only [sirsiVaccineReducedField_zero] using
    exists_unique_globalForwardODESol_sirsiVaccineReduced α θ hμ hγ hβ₁ hβ₂ hβ₃ le_rfl hx₀

/-- **Non-degenerate intended-domain well-posedness witness**: at positive epidemiological rates
`N = 1000`, `μ = 1 / 100`, `γ = 1 / 10`, `α = 1 / 2`, `θ = 1 / 5 ∈ (0, 1)`, `β₁ = 1 / 10`,
`β₂ = 1 / 20`, `β₃ = 1 / 10`, `ω = 1 / 20`, and initial reduced state
`x₀ = (99 / 100, 1 / 100, 0)`, we have `0 < N`, `0 < θ ∧ θ < 1`, `x₀ ∈ sirsiReducedSimplex`,
`N • sirsiLiftFour x₀ ∈ massSimplex (Fin 4) N`, and global forward trajectories on
`massSimplex (Fin 4) N` for `sirsiPopField` and on `sirsiReducedSimplex` for
`sirsiVaccineReducedField`. -/
theorem sirsiModels_wellPosedness_witness :
    let N : ℝ := 1000
    let μ : ℝ := 1 / 100
    let γ : ℝ := 1 / 10
    let α : ℝ := 1 / 2
    let θ : ℝ := 1 / 5
    let β₁ : ℝ := 1 / 10
    let β₂ : ℝ := 1 / 20
    let β₃ : ℝ := 1 / 10
    let ω : ℝ := 1 / 20
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![99 / 100, 1 / 100, 0]
    0 < N ∧ (0 < θ ∧ θ < 1) ∧ x₀ ∈ sirsiReducedSimplex ∧
      N • sirsiLiftFour x₀ ∈ massSimplex (Fin 4) N ∧
      (∃ X : ℝ → EuclideanSpace ℝ (Fin 4),
        IsGlobalForwardODESol (sirsiPopField N μ γ α θ β₁ β₂ β₃)
          (massSimplex (Fin 4) N) (N • sirsiLiftFour x₀) X) ∧
      (∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGlobalForwardODESol (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
          sirsiReducedSimplex x₀ x) := by
  intro N μ γ α θ β₁ β₂ β₃ ω x₀
  have hN : 0 < N := by norm_num [N]
  have hθ : 0 < θ ∧ θ < 1 := by norm_num [θ]
  have hx₀ : x₀ ∈ sirsiReducedSimplex := by
    rw [mem_sirsiReducedSimplex_iff]
    change (0 : ℝ) ≤ 99 / 100 ∧ (0 : ℝ) ≤ 1 / 100 ∧ (0 : ℝ) ≤ 0 ∧
      (99 / 100 : ℝ) + 1 / 100 + 0 ≤ 1
    norm_num
  have hX₀ : N • sirsiLiftFour x₀ ∈ massSimplex (Fin 4) N :=
    (smul_mem_massSimplex_iff hN).mpr (sirsiLiftFour_mem_massSimplex_iff.mpr hx₀)
  obtain ⟨X, hX, _⟩ := exists_unique_globalForwardODESol_sirsiPop α θ hN
    (by norm_num [μ] : 0 ≤ μ) (by norm_num [γ] : 0 ≤ γ) (by norm_num [β₁] : 0 ≤ β₁)
    (by norm_num [β₂] : 0 ≤ β₂) (by norm_num [β₃] : 0 ≤ β₃) hX₀
  obtain ⟨x, hx, _⟩ := exists_unique_globalForwardODESol_sirsiVaccineReduced α θ
    (by norm_num [μ] : 0 ≤ μ) (by norm_num [γ] : 0 ≤ γ) (by norm_num [β₁] : 0 ≤ β₁)
    (by norm_num [β₂] : 0 ≤ β₂) (by norm_num [β₃] : 0 ≤ β₃) (by norm_num [ω] : 0 ≤ ω) hx₀
  exact ⟨hN, hθ, hx₀, hX₀, ⟨X, hX⟩, ⟨x, hx⟩⟩

end ReductionsAndWellPosedness

end Papers.arxiv_2104_07402
