module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Soize, "Stochastic elliptic
   operators defined by non-gaussian random fields with uncertain spectrum", arXiv:2106.07706,
   https://arxiv.org/abs/2106.07706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2106_07706.SpectralMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Uncertain Discretized Dimensionless Spectral Measure

This module proves the deterministic and probabilistic properties of the parameterized discretized
dimensionless spectral measure `μ̃_G^ν(dτ; [y])` and random weights `χ̃_β^Δ([Y])` from
Subsection 3.3 (`\label{definition:4}` and `\label{proposition:2}`) of Christian Soize,
*Stochastic elliptic operators defined by non-gaussian random fields with uncertain spectrum*
(`arXiv:2106.07706v1`), together with the vanishing-denominator discontinuity counterexample on
`𝒞_y`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07706.isCompact_paramSpaceY`,
  `Papers.arxiv_2106_07706.nominalParamY_mem_paramSpaceY`,
  `Papers.arxiv_2106_07706.unitSampleWeight_embedHalfGrid_foldToHalfGrid`: compactness of the
  parameter cube `𝒞_y`, nominal midpoint membership, and quadrant-symmetry weight folding.
* `Papers.arxiv_2106_07706.continuousOn_perturbedSampleWeight`,
  `Papers.arxiv_2106_07706.exists_bound_perturbedSampleWeight`,
  `Papers.arxiv_2106_07706.sum_perturbedSampleWeight_eq_one`,
  `Papers.arxiv_2106_07706.perturbedSampleWeight_nominal`,
  `Papers.arxiv_2106_07706.perturbedSampleWeight_nominal_of_sum_eq_one`,
  `Papers.arxiv_2106_07706.abs_perturbedSampleWeight_nominal_sub_le`: Proposition 2(i)
  continuity, boundedness, unit sum, and nominal recovery/approximation bounds for `χ̃_β^Δ`.
* `Papers.arxiv_2106_07706.isUniform_Icc_iff_hasLaw_uniformMeasure`,
  `Papers.arxiv_2106_07706.ae_mem_paramSpaceY`,
  `Papers.arxiv_2106_07706.integral_paramY_eq_nominal`,
  `Papers.arxiv_2106_07706.map_uncurry_paramY_eq_pi`,
  `Papers.arxiv_2106_07706.memLp_comp_paramY_of_continuousOn`,
  `Papers.arxiv_2106_07706.memLp_halfAmplitude`: Proposition 2(ii) uniform parameter matrix
  support, expectation `E{[Y]} = [y̲]`, product law, and `L²` integrability of `A_{β̂}`.
* `Papers.arxiv_2106_07706.memLp_perturbedSampleWeight`,
  `Papers.arxiv_2106_07706.ae_perturbedSampleWeight_nonneg`,
  `Papers.arxiv_2106_07706.ae_perturbedSampleWeight_pos`,
  `Papers.arxiv_2106_07706.ae_sum_perturbedSampleWeight_eq_one`: Proposition 2(iii) second-order
  integrability, positivity, and almost-sure unit sum of `χ̃_β^Δ([Y])`.
* `Papers.arxiv_2106_07706.perturbedDimensionlessMeasure_univ_eq_one`,
  `Papers.arxiv_2106_07706.isProbabilityMeasure_perturbedDimensionlessMeasure`,
  `Papers.arxiv_2106_07706.perturbedDimensionlessMeasure_nominal`,
  `Papers.arxiv_2106_07706.perturbedDimensionlessMeasure_nominal_of_sum_eq_one`: Proposition 2(iv)
  total mass and nominal approximation of `μ̃_G^ν(dτ; [y])`.
* `Papers.arxiv_2106_07706.unitTriangularDensity`,
  `Papers.arxiv_2106_07706.not_exists_continuousOn_ratio_vanishingModFactor`,
  `Papers.arxiv_2106_07706.not_continuousOn_perturbedSampleWeight_vanishingModFactor`:
  counterexample showing that without a positive-denominator bound on `𝒞_y`, admissible modulation
  factors can vanish in the interior of `𝒞_y` with distinct directional limits.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`):
  `\label{definition:4}`,
  `\label{proposition:2}`.

## Formalization Notes

* In `\label{proposition:2}` (`arXiv:2106.07706v1`), continuity of `χ̃_β^Δ` and unit total mass on
  `𝒞_y` require `∑_{β' ∈ ℬ} a_{β'}([y])² > 0` across `𝒞_y`
  (`not_exists_continuousOn_ratio_vanishingModFactor`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

/-! ### 1. Parameterized Uncertain Spectral Weights and Probability Properties -/

/-- Compactness of the matrix parameter cube `𝒞_y = [0, 1]^{3 × ν̂_s}`. -/
theorem isCompact_paramSpaceY (νh : ℕ) : IsCompact (paramSpaceY νh) := by
  rw [show paramSpaceY νh =
      Set.univ.pi fun _ : Fin 3 ↦ Set.univ.pi fun _ : Fin νh ↦ Icc (0 : ℝ) 1 by
    ext y; rw [mem_paramSpaceY_iff]
    exact ⟨fun h j _ b _ ↦ h j b, fun h j b ↦ h j trivial b trivial⟩]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Membership `[y̲] ∈ 𝒞_y` of the nominal midpoint parameter matrix. -/
theorem nominalParamY_mem_paramSpaceY (νh : ℕ) : nominalParamY νh ∈ paramSpaceY νh :=
  (mem_paramSpaceY_iff νh _).mpr fun _ _ ↦ by rw [nominalParamY_apply]; constructor <;> norm_num

private lemma apply_eq_of_quadrant_symm {χ : Space3 → ℝ}
    (hχ_symm : ∀ (j : Fin 3) (τ : Space3), χ (quadrantFlip j τ) = χ τ) {τ₁ τ₂ : Space3}
    (hcoord : ∀ j : Fin 3, τ₁ j = τ₂ j ∨ τ₁ j = -τ₂ j) : χ τ₁ = χ τ₂ := by
  let f₀ : Space3 := if τ₁ 0 = τ₂ 0 then τ₂ else quadrantFlip 0 τ₂
  let f₁ : Space3 := if τ₁ 1 = τ₂ 1 then f₀ else quadrantFlip 1 f₀
  let f₂ : Space3 := if τ₁ 2 = τ₂ 2 then f₁ else quadrantFlip 2 f₁
  have hf₀ : χ f₀ = χ τ₂ := by dsimp [f₀]; split_ifs <;> simp [hχ_symm]
  have hf₁ : χ f₁ = χ f₀ := by dsimp [f₁]; split_ifs <;> simp [hχ_symm]
  have hf₂ : χ f₂ = χ f₁ := by dsimp [f₂]; split_ifs <;> simp [hχ_symm]
  have heq : f₂ = τ₁ := by
    ext j; fin_cases j
    · have h0 := hcoord 0; dsimp [f₂, f₁, f₀]; split_ifs <;> simp_all
    · have h1 := hcoord 1; dsimp [f₂, f₁, f₀]; split_ifs <;> simp_all
    · have h2 := hcoord 2; dsimp [f₂, f₁, f₀]; split_ifs <;> simp_all
  rw [← heq, hf₂, hf₁, hf₀]

/-- Quadrant-symmetric dimensionless densities assign identical weights to `β` and its folded
positive-octant representative `embedHalfGrid (foldToHalfGrid β)`. -/
theorem unitSampleWeight_embedHalfGrid_foldToHalfGrid {νh : ℕ} {χ : Space3 → ℝ}
    (hχ_symm : ∀ (j : Fin 3) (τ : Space3), χ (quadrantFlip j τ) = χ τ)
    (β : SpectralGrid νh) :
    unitSampleWeight χ νh (embedHalfGrid (foldToHalfGrid β)) = unitSampleWeight χ νh β := by
  have hb0 := (β 0).2
  have hνhR : (νh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [unitSampleWeight_def, unitSampleWeight_def]; congr 1
  refine apply_eq_of_quadrant_symm hχ_symm fun j ↦ ?_
  rw [unitGridPoint_apply, unitGridPoint_apply, embedHalfGrid_def,
    unitGridCoord_def, unitGridCoord_def]; dsimp only
  rw [foldToHalfGrid_apply, foldToHalfIndex_def]
  split_ifs with hlt
  · left; rfl
  · right
    have h1 : 2 * νh - 1 - (β j).1 + (1 + (β j).1) = 2 * νh := by have := (β j).2; omega
    have hcast : ((2 * νh - 1 - (β j).1 : ℕ) : ℝ) + (1 + ((β j).1 : ℝ)) = 2 * (νh : ℝ) := by
      exact_mod_cast h1
    dsimp only
    rw [show ((2 * νh - 1 - (β j).1 : ℕ) : ℝ) = 2 * (νh : ℝ) - 1 - ((β j).1 : ℝ) by linarith]
    field_simp; ring

/-- Nonnegativity `0 ≤ χ̃_β^Δ([y])` of the normalized perturbed sample weights. -/
theorem perturbedSampleWeight_nonneg {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (β : SpectralGrid νh) :
    0 ≤ perturbedSampleWeight χ q y β := by
  rw [perturbedSampleWeight_def]
  exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Pointwise upper bound `χ̃_β^Δ([y]) ≤ 1` on the normalized perturbed sample weights. -/
theorem perturbedSampleWeight_le_one {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (β : SpectralGrid νh) :
    perturbedSampleWeight χ q y β ≤ 1 := by
  rw [perturbedSampleWeight_def]
  by_cases hsum : ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2 = 0
  · simp [hsum]
  · have hpos : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hsum)
    rw [← div_eq_mul_inv, div_le_one hpos]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ β)

/-- Continuity of `[y] ↦ χ̃_β^Δ([y])` on `𝒞_y` when `q_{β̂}` is continuous on `𝒞_y` and the
squared-amplitude denominator stays strictly positive on `𝒞_y`. -/
theorem continuousOn_perturbedSampleWeight {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hq : ∀ βh : HalfSpectralGrid νh, ContinuousOn (q βh) (paramSpaceY νh))
    (hpos : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    (β : SpectralGrid νh) :
    ContinuousOn (fun y ↦ perturbedSampleWeight χ q y β) (paramSpaceY νh) := by
  have hcont_full : ∀ β' : SpectralGrid νh,
      ContinuousOn (fun y ↦ fullAmplitude χ q y β' ^ 2) (paramSpaceY νh) := fun β' ↦ by
    rw [show (fun y ↦ fullAmplitude χ q y β' ^ 2) = fun y ↦
        (√(unitSampleWeight χ νh (embedHalfGrid (foldToHalfGrid β'))) *
          q (foldToHalfGrid β') y) ^ 2 by
      ext y; rw [fullAmplitude_def, halfAmplitude_def]]
    exact (continuousOn_const.mul (hq (foldToHalfGrid β'))).pow 2
  have hcont_sum : ∀ S : Finset (SpectralGrid νh),
      ContinuousOn (fun y ↦ ∑ β' ∈ S, fullAmplitude χ q y β' ^ 2) (paramSpaceY νh) := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      exact ((hcont_full a).add ih).congr fun y _ ↦ Finset.sum_insert ha
  rw [show (fun y ↦ perturbedSampleWeight χ q y β) = fun y ↦
      fullAmplitude χ q y β ^ 2 * (∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)⁻¹ by
    ext y; exact perturbedSampleWeight_def χ q y β]
  exact (hcont_full β).mul ((hcont_sum Finset.univ).inv₀ fun y hy ↦ (hpos y hy).ne')

/-- Boundedness of `χ̃_β^Δ` on the compact parameter space `𝒞_y`. -/
theorem exists_bound_perturbedSampleWeight {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (β : SpectralGrid νh) :
    ∃ M : ℝ, ∀ y ∈ paramSpaceY νh, |perturbedSampleWeight χ q y β| ≤ M :=
  ⟨1, fun y _ ↦ abs_le.mpr
    ⟨by linarith [perturbedSampleWeight_nonneg χ q y β], perturbedSampleWeight_le_one χ q y β⟩⟩

/-- Normalization `∑_{β ∈ ℬ} χ̃_β^Δ([y]) = 1` whenever the squared-amplitude sum is positive. -/
theorem sum_perturbedSampleWeight_eq_one {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ} {y : Matrix (Fin 3) (Fin νh) ℝ}
    (hpos : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2) :
    ∑ β : SpectralGrid νh, perturbedSampleWeight χ q y β = 1 := by
  simp only [perturbedSampleWeight_def, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hpos.ne'

/-- Evaluation of `χ̃_β^Δ([y̲])` at the nominal midpoint matrix `[y̲]` under quadrant symmetry. -/
theorem perturbedSampleWeight_nominal {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hχ_nonneg : ∀ τ : Space3, 0 ≤ χ τ)
    (hχ_symm : ∀ (j : Fin 3) (τ : Space3), χ (quadrantFlip j τ) = χ τ)
    (hq_nom : ∀ βh : HalfSpectralGrid νh, q βh (nominalParamY νh) = 1)
    (β : SpectralGrid νh) :
    perturbedSampleWeight χ q (nominalParamY νh) β =
      unitSampleWeight χ νh β / ∑ β' : SpectralGrid νh, unitSampleWeight χ νh β' := by
  have hsq : ∀ β' : SpectralGrid νh,
      fullAmplitude χ q (nominalParamY νh) β' ^ 2 = unitSampleWeight χ νh β' := fun β' ↦ by
    have hw_nn : 0 ≤ unitSampleWeight χ νh (embedHalfGrid (foldToHalfGrid β')) := by
      rw [unitSampleWeight_def]; exact mul_nonneg (by positivity) (hχ_nonneg _)
    rw [fullAmplitude_def, halfAmplitude_def, hq_nom, mul_one, Real.sq_sqrt hw_nn,
      unitSampleWeight_embedHalfGrid_foldToHalfGrid hχ_symm]
  simp [perturbedSampleWeight_def, hsq, div_eq_mul_inv]

/-- Exact nominal recovery `χ̃_β^Δ([y̲]) = χ_β^Δ` when `∑_{β' ∈ ℬ} χ_{β'}^Δ = 1`. -/
theorem perturbedSampleWeight_nominal_of_sum_eq_one {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hχ_nonneg : ∀ τ : Space3, 0 ≤ χ τ)
    (hχ_symm : ∀ (j : Fin 3) (τ : Space3), χ (quadrantFlip j τ) = χ τ)
    (hq_nom : ∀ βh : HalfSpectralGrid νh, q βh (nominalParamY νh) = 1)
    (hsum : ∑ β' : SpectralGrid νh, unitSampleWeight χ νh β' = 1) (β : SpectralGrid νh) :
    perturbedSampleWeight χ q (nominalParamY νh) β = unitSampleWeight χ νh β := by
  rw [perturbedSampleWeight_nominal hχ_nonneg hχ_symm hq_nom, hsum, div_one]

/-- Quantitative nominal approximation bound `|χ̃_β^Δ([y̲]) - χ_β^Δ| ≤ (ε_s / (1 - ε_s)) χ_β^Δ`
whenever `|∑_{β' ∈ ℬ} χ_{β'}^Δ - 1| ≤ ε_s < 1`. -/
theorem abs_perturbedSampleWeight_nominal_sub_le {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ} {εs : ℝ}
    (hχ_nonneg : ∀ τ : Space3, 0 ≤ χ τ)
    (hχ_symm : ∀ (j : Fin 3) (τ : Space3), χ (quadrantFlip j τ) = χ τ)
    (hq_nom : ∀ βh : HalfSpectralGrid νh, q βh (nominalParamY νh) = 1) (hεs_lt : εs < 1)
    (happrox : |∑ β' : SpectralGrid νh, unitSampleWeight χ νh β' - 1| ≤ εs)
    (β : SpectralGrid νh) :
    |perturbedSampleWeight χ q (nominalParamY νh) β - unitSampleWeight χ νh β| ≤
      (εs / (1 - εs)) * unitSampleWeight χ νh β := by
  let S : ℝ := ∑ β' : SpectralGrid νh, unitSampleWeight χ νh β'
  have hS_ge : 1 - εs ≤ S := by linarith [(abs_le.mp happrox).1]
  have h1m : 0 < 1 - εs := by linarith
  have hS_pos : 0 < S := lt_of_lt_of_le h1m hS_ge
  have hw_nn : 0 ≤ unitSampleWeight χ νh β := by
    rw [unitSampleWeight_def]; exact mul_nonneg (by positivity) (hχ_nonneg _)
  rw [perturbedSampleWeight_nominal hχ_nonneg hχ_symm hq_nom]
  change |unitSampleWeight χ νh β / S - unitSampleWeight χ νh β| ≤ _
  have hdiff : unitSampleWeight χ νh β / S - unitSampleWeight χ νh β =
      unitSampleWeight χ νh β * ((1 - S) / S) := by field_simp
  rw [hdiff, abs_mul, abs_of_nonneg hw_nn, abs_div, abs_of_pos hS_pos, abs_sub_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_iff₀ hS_pos h1m).mpr (by nlinarith [happrox, abs_nonneg (S - 1)])) hw_nn

/-- Equivalence between `MeasureTheory.pdf.IsUniform` on `[a, b]` and `HasLaw` with
`TauCeti.Probability.uniformMeasure a b`. -/
theorem isUniform_Icc_iff_hasLaw_uniformMeasure {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {X : Θ → ℝ} {a b : ℝ} :
    pdf.IsUniform X (Icc a b) P ↔ HasLaw X (TauCeti.Probability.uniformMeasure a b) P := by
  have hcond : ProbabilityTheory.cond volume (Icc a b) =
      TauCeti.Probability.uniformMeasure a b := by
    rw [ProbabilityTheory.cond, Real.volume_Icc, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
      TauCeti.Probability.uniformMeasure_eq_smul]
  rw [pdf.IsUniform, hcond]

/-- Almost-sure membership `[Y] ∈ 𝒞_y` when each entry `[Y]_{j, β̂}` is uniformly distributed on
`[0, 1]`. -/
theorem ae_mem_paramSpaceY {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} {νh : ℕ}
    {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P) :
    ∀ᵐ ω ∂P, Y ω ∈ paramSpaceY νh := by
  have hentry : ∀ (j : Fin 3) (b : Fin νh), ∀ᵐ ω ∂P, Y ω j b ∈ Icc (0 : ℝ) 1 := fun j b ↦ by
    let X : Θ → ℝ := fun ω ↦ Y ω j b
    have hLaw : HasLaw X (TauCeti.Probability.uniformMeasure 0 1) P :=
      isUniform_Icc_iff_hasLaw_uniformMeasure.mp (hUnif j b)
    have hae_Ioc : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1, x ∈ Ioc (0 : ℝ) 1 :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hae_X : ∀ᵐ ω ∂P, X ω ∈ Ioc (0 : ℝ) 1 :=
      (ae_map_iff hLaw.aemeasurable
        (measurableSet_Ioc : MeasurableSet {x : ℝ | x ∈ Ioc 0 1})).mp (hLaw.map_eq.symm ▸ hae_Ioc)
    filter_upwards [hae_X] with ω hω using Ioc_subset_Icc_self hω
  filter_upwards [eventually_all.mpr fun j ↦ eventually_all.mpr fun b ↦ hentry j b] with ω hω
    using (mem_paramSpaceY_iff νh (Y ω)).mpr hω

/-- Entrywise expectation `E{[Y]_{j, β̂}} = [y̲]_{j, β̂} = 1 / 2` for uniform `[0, 1]` entries. -/
theorem integral_paramY_eq_nominal {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} {νh : ℕ}
    {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P)
    (j : Fin 3) (b : Fin νh) : ∫ ω, Y ω j b ∂P = nominalParamY νh j b := by
  have hLaw : HasLaw (fun ω ↦ Y ω j b) (TauCeti.Probability.uniformMeasure 0 1) P :=
    isUniform_Icc_iff_hasLaw_uniformMeasure.mp (hUnif j b)
  have hmap := integral_map hLaw.aemeasurable aestronglyMeasurable_id
  rw [hLaw.map_eq] at hmap
  dsimp only [id] at hmap
  rw [← hmap, TauCeti.Probability.integral_id_uniformMeasure zero_lt_one, nominalParamY_apply]
  norm_num

/-- Joint product law on `[0, 1]^{3 × ν̂_s}` of the `3 ν̂_s` independent uniform entries of
`[Y]`. -/
theorem map_uncurry_paramY_eq_pi {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} {νh : ℕ}
    {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hIndep : iIndepFun (fun jb : Fin 3 × Fin νh ↦ fun ω ↦ Y ω jb.1 jb.2) P)
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P) :
    P.map (fun ω (jb : Fin 3 × Fin νh) ↦ Y ω jb.1 jb.2) =
      Measure.pi (fun _ : Fin 3 × Fin νh ↦ TauCeti.Probability.uniformMeasure 0 1) := by
  refine (ProbabilityTheory.iIndepFun.map_fun_eq_pi_map
    (fun jb : Fin 3 × Fin νh ↦ (hUnif jb.1 jb.2).aemeasurable) hIndep).trans ?_
  congr 1; funext jb
  exact (isUniform_Icc_iff_hasLaw_uniformMeasure.mp (hUnif jb.1 jb.2)).map_eq

/-- Second-order integrability `F([Y]) ∈ L²(P)` for any function `F` continuous on `𝒞_y` when
each entry of `[Y]` is uniformly distributed on `[0, 1]`. -/
theorem memLp_comp_paramY_of_continuousOn {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {νh : ℕ} {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P)
    {F : Matrix (Fin 3) (Fin νh) ℝ → ℝ} (hF : ContinuousOn F (paramSpaceY νh)) :
    MemLp (fun ω ↦ F (Y ω)) 2 P := by
  have hY_meas : AEMeasurable Y P := by
    change AEMeasurable (fun ω (j : Fin 3) (b : Fin νh) ↦ Y ω j b) P
    exact aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_pi_iff.mpr fun b ↦ (hUnif j b).aemeasurable
  let clamp : Matrix (Fin 3) (Fin νh) ℝ → paramSpaceY νh := fun y ↦
    ⟨fun j b ↦ max 0 (min 1 (y j b)), (mem_paramSpaceY_iff νh _).mpr fun j b ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp := Continuous.subtype_mk (by fun_prop) _
  let g : Matrix (Fin 3) (Fin νh) ℝ → ℝ := fun y ↦ (paramSpaceY νh).domRestrict F (clamp y)
  have hg_cont : Continuous g :=
    (continuousOn_iff_continuous_domRestrict.mp hF).comp hclamp_cont
  have hg_eq : ∀ y ∈ paramSpaceY νh, g y = F y := fun y hy ↦ by
    have hcl : clamp y = ⟨y, hy⟩ := by
      ext j b
      have hmem := (mem_paramSpaceY_iff νh y).mp hy j b
      dsimp [clamp]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
    dsimp [g]; rw [hcl]
  rcases (isCompact_paramSpaceY νh).exists_bound_of_continuousOn hF with ⟨C, hC⟩
  have hae_mem := ae_mem_paramSpaceY hUnif
  have hae_eq : (fun ω ↦ g (Y ω)) =ᵐ[P] fun ω ↦ F (Y ω) := by
    filter_upwards [hae_mem] with ω hω using hg_eq (Y ω) hω
  refine MemLp.of_bound
    ((hg_cont.measurable.comp_aemeasurable hY_meas).aestronglyMeasurable.congr hae_eq) C ?_
  filter_upwards [hae_mem] with ω hω using hC (Y ω) hω

/-- Second-order integrability `A_{β̂} = a_{β̂}([Y]) ∈ L²(P)` for every `β̂ ∈ ℬ̂`. -/
theorem memLp_halfAmplitude {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P)
    {βh : HalfSpectralGrid νh} (hq : ContinuousOn (q βh) (paramSpaceY νh)) :
    MemLp (fun ω ↦ halfAmplitude χ q (Y ω) βh) 2 P :=
  memLp_comp_paramY_of_continuousOn (F := fun y ↦ halfAmplitude χ q y βh) hUnif (by
    rw [show (fun y ↦ halfAmplitude χ q y βh) =
        fun y ↦ √(unitSampleWeight χ νh (embedHalfGrid βh)) * q βh y by
      ext y; exact halfAmplitude_def χ q y βh]
    exact continuousOn_const.mul hq)

/-- Second-order integrability `χ̃_β^Δ([Y]) ∈ L²(P)` for every `β ∈ ℬ`. -/
theorem memLp_perturbedSampleWeight {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P)
    (hq : ∀ βh : HalfSpectralGrid νh, ContinuousOn (q βh) (paramSpaceY νh))
    (hpos : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    (β : SpectralGrid νh) :
    MemLp (fun ω ↦ perturbedSampleWeight χ q (Y ω) β) 2 P :=
  memLp_comp_paramY_of_continuousOn (F := fun y ↦ perturbedSampleWeight χ q y β) hUnif
    (continuousOn_perturbedSampleWeight hq hpos β)

/-- Almost-sure nonnegativity `0 ≤ χ̃_β^Δ([Y])` of the random perturbed sample weights. -/
theorem ae_perturbedSampleWeight_nonneg {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    {νh : ℕ} (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (Y : Θ → Matrix (Fin 3) (Fin νh) ℝ) (β : SpectralGrid νh) :
    ∀ᵐ ω ∂P, 0 ≤ perturbedSampleWeight χ q (Y ω) β :=
  Filter.Eventually.of_forall fun ω ↦ perturbedSampleWeight_nonneg χ q (Y ω) β

/-- Almost-sure strict positivity `0 < χ̃_β^Δ([Y])` when the underlying half-grid weight is
positive and `q_{β̂}([Y]) ≠ 0` almost surely. -/
theorem ae_perturbedSampleWeight_pos {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ} {νh : ℕ}
    {χ : Space3 → ℝ} {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P)
    (hpos : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    {β : SpectralGrid νh}
    (hw_pos : 0 < unitSampleWeight χ νh (embedHalfGrid (foldToHalfGrid β)))
    (hq_ne : ∀ᵐ ω ∂P, q (foldToHalfGrid β) (Y ω) ≠ 0) :
    ∀ᵐ ω ∂P, 0 < perturbedSampleWeight χ q (Y ω) β := by
  filter_upwards [ae_mem_paramSpaceY hUnif, hq_ne] with ω hmem hne
  rw [perturbedSampleWeight_def, fullAmplitude_def, halfAmplitude_def]
  exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hw_pos).ne' hne))
    (inv_pos.mpr (hpos (Y ω) hmem))

/-- Almost-sure normalization `∑_{β ∈ ℬ} χ̃_β^Δ([Y]) = 1` under uniform `[0, 1]` entries. -/
theorem ae_sum_perturbedSampleWeight_eq_one {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {νh : ℕ} {χ : Space3 → ℝ} {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hUnif : ∀ (j : Fin 3) (b : Fin νh), pdf.IsUniform (fun ω ↦ Y ω j b) (Icc (0 : ℝ) 1) P)
    (hpos : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2) :
    ∀ᵐ ω ∂P, ∑ β : SpectralGrid νh, perturbedSampleWeight χ q (Y ω) β = 1 := by
  filter_upwards [ae_mem_paramSpaceY hUnif] with ω hmem
  exact sum_perturbedSampleWeight_eq_one (hpos (Y ω) hmem)

/-- Total mass `μ̃_G^ν(ℝ³; [y]) = 1` of the parameterized dimensionless spectral measure for
every `[y] ∈ 𝒞_y`. -/
theorem perturbedDimensionlessMeasure_univ_eq_one {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ} {y : Matrix (Fin 3) (Fin νh) ℝ}
    (hpos : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2) :
    (perturbedDimensionlessMeasure χ q y : Measure Space3) univ = 1 := by
  have hmeas : (perturbedDimensionlessMeasure χ q y : Measure Space3) =
      ∑ β : SpectralGrid νh, Real.toNNReal (perturbedSampleWeight χ q y β) •
        Measure.dirac (unitGridPoint νh β) := by
    rw [perturbedDimensionlessMeasure_def, FiniteMeasure.toMeasure_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [FiniteMeasure.toMeasure_smul, diracFiniteMeasure_toMeasure]
  have hint := (integral_finset_sum_dirac Finset.univ
    (fun β ↦ Real.toNNReal (perturbedSampleWeight χ q y β))
    (unitGridPoint νh) (fun _ ↦ (1 : ℝ))).2
  rw [← hmeas, integral_const, smul_eq_mul, mul_one, Measure.real] at hint
  refine (ENNReal.toReal_eq_one_iff _).mp (hint.trans ?_)
  refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans (sum_perturbedSampleWeight_eq_one hpos)
  rw [mul_one, Real.coe_toNNReal _ (perturbedSampleWeight_nonneg χ q y β)]

/-- For every `[y] ∈ 𝒞_y` with positive denominator, `μ̃_G^ν(·; [y])` is a probability measure on
`ℝ³`. -/
theorem isProbabilityMeasure_perturbedDimensionlessMeasure {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hpos : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    {y : Matrix (Fin 3) (Fin νh) ℝ} (hy : y ∈ paramSpaceY νh) :
    IsProbabilityMeasure (perturbedDimensionlessMeasure χ q y : Measure Space3) :=
  ⟨perturbedDimensionlessMeasure_univ_eq_one (hpos y hy)⟩

/-- Nominal rescaling identity `μ̃_G^ν(·; [y̲]) = (∑_{β'} χ_{β'}^Δ)⁻¹ • μ_G^ν` under quadrant
symmetry. -/
theorem perturbedDimensionlessMeasure_nominal {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hχ_nonneg : ∀ τ : Space3, 0 ≤ χ τ)
    (hχ_symm : ∀ (j : Fin 3) (τ : Space3), χ (quadrantFlip j τ) = χ τ)
    (hq_nom : ∀ βh : HalfSpectralGrid νh, q βh (nominalParamY νh) = 1) :
    perturbedDimensionlessMeasure χ q (nominalParamY νh) =
      Real.toNNReal (∑ β' : SpectralGrid νh, unitSampleWeight χ νh β')⁻¹ •
        dimensionlessDiscretizedMeasure χ νh := by
  rw [perturbedDimensionlessMeasure_def, dimensionlessDiscretizedMeasure_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [perturbedSampleWeight_nominal hχ_nonneg hχ_symm hq_nom, div_eq_mul_inv, mul_comm,
    Real.toNNReal_mul (inv_nonneg.mpr (Finset.sum_nonneg fun β' _ ↦ by
      rw [unitSampleWeight_def]; exact mul_nonneg (by positivity) (hχ_nonneg _))), mul_smul]

/-- Exact nominal measure identity `μ̃_G^ν(·; [y̲]) = μ_G^ν` when `∑_{β' ∈ ℬ} χ_{β'}^Δ = 1`. -/
theorem perturbedDimensionlessMeasure_nominal_of_sum_eq_one {νh : ℕ} {χ : Space3 → ℝ}
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hχ_nonneg : ∀ τ : Space3, 0 ≤ χ τ)
    (hχ_symm : ∀ (j : Fin 3) (τ : Space3), χ (quadrantFlip j τ) = χ τ)
    (hq_nom : ∀ βh : HalfSpectralGrid νh, q βh (nominalParamY νh) = 1)
    (hsum : ∑ β' : SpectralGrid νh, unitSampleWeight χ νh β' = 1) :
    perturbedDimensionlessMeasure χ q (nominalParamY νh) =
      dimensionlessDiscretizedMeasure χ νh := by
  rw [perturbedDimensionlessMeasure_nominal hχ_nonneg hχ_symm hq_nom, hsum, inv_one,
    Real.toNNReal_one, one_smul]

/-! ### 2. Vanishing-Denominator Discontinuity Counterexample on `𝒞_y` -/

/-- Separable dimensionless triangular density `χ(τ) = ∏_{j=1}³ max(1 - |τ_j|, 0)` on `[-1, 1]³`. -/
def unitTriangularDensity (τ : Space3) : ℝ :=
  ∏ j : Fin 3, max (1 - |τ j|) 0

theorem unitTriangularDensity_def (τ : Space3) :
    unitTriangularDensity τ = ∏ j : Fin 3, max (1 - |τ j|) 0 := by
  unfold unitTriangularDensity; rfl

@[simp]
theorem unitTriangularDensity_apply (τ : Space3) :
    unitTriangularDensity τ = ∏ j : Fin 3, max (1 - |τ j|) 0 := by
  unfold unitTriangularDensity; rfl

/-- Exact midpoint sample mass `∑_{β ∈ ℬ} χ_β^Δ = 1` of `unitTriangularDensity` at `ν̂_s = 2`
(`ν_s = 4`). -/
theorem sum_unitSampleWeight_unitTriangular_two :
    ∑ β : SpectralGrid 2, unitSampleWeight unitTriangularDensity 2 β = 1 := by
  have hfact : (∑ β : SpectralGrid 2, unitSampleWeight unitTriangularDensity 2 β) =
      ∑ β : Fin 3 → Fin 4, ∏ j : Fin 3, ((1 / 2 : ℝ) * max (1 - |unitGridCoord 2 (β j)|) 0) :=
    Finset.sum_congr rfl fun β _ ↦ by
      rw [unitSampleWeight_def, unitTriangularDensity_apply, Fin.prod_univ_three,
        Fin.prod_univ_three]
      simp only [unitGridPoint_apply]; norm_num; ring
  rw [hfact, ← Fintype.prod_sum (fun _ : Fin 3 ↦ fun b : Fin 4 ↦
    (1 / 2 : ℝ) * max (1 - |unitGridCoord 2 b|) 0), Fin.prod_univ_three]
  have h1d : (∑ b : Fin 4, (1 / 2 : ℝ) * max (1 - |unitGridCoord 2 b|) 0) = 1 := by
    rw [Fin.sum_univ_four]; simp only [unitGridCoord_def]; norm_num
  rw [h1d]; norm_num

/-- Admissible separable modulation factor `q_{β̂}([y]) = ∏_{j=1}³ (1 + √12 ([y]_{j, β̂_j} - 1/2))`
with unit hyperparameter `δ_j = 1 > 1 / √3` on `𝒞_y` for `ν̂_s = 2`. -/
def vanishingModFactor (βh : HalfSpectralGrid 2) (y : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  ∏ j : Fin 3, (1 + √12 * (y j (βh j) - 1 / 2))

theorem vanishingModFactor_def (βh : HalfSpectralGrid 2) (y : Matrix (Fin 3) (Fin 2) ℝ) :
    vanishingModFactor βh y = ∏ j : Fin 3, (1 + √12 * (y j (βh j) - 1 / 2)) := by
  unfold vanishingModFactor; rfl

@[simp]
theorem vanishingModFactor_apply (βh : HalfSpectralGrid 2) (y : Matrix (Fin 3) (Fin 2) ℝ) :
    vanishingModFactor βh y = ∏ j : Fin 3, (1 + √12 * (y j (βh j) - 1 / 2)) := by
  unfold vanishingModFactor; rfl

/-- Continuity of `vanishingModFactor βh` on `𝒞_y`. -/
theorem continuousOn_vanishingModFactor (βh : HalfSpectralGrid 2) :
    ContinuousOn (vanishingModFactor βh) (paramSpaceY 2) := by
  unfold vanishingModFactor; exact Continuous.continuousOn (by fun_prop)

/-- Nominal normalization `vanishingModFactor βh [y̲] = 1`. -/
theorem vanishingModFactor_nominal (βh : HalfSpectralGrid 2) :
    vanishingModFactor βh (nominalParamY 2) = 1 := by
  simp [vanishingModFactor_apply]

/-- Interior parameter matrix `[y₀]_{j, b} = 1 / 2 - 1 / √12 ∈ (0, 1)` where all amplitudes
vanish simultaneously. -/
def singularParamY : Matrix (Fin 3) (Fin 2) ℝ :=
  fun _ _ ↦ 1 / 2 - 1 / √12

theorem singularParamY_def : singularParamY = fun _ _ ↦ 1 / 2 - 1 / √12 := by
  unfold singularParamY; rfl

@[simp]
theorem singularParamY_apply (j : Fin 3) (b : Fin 2) :
    singularParamY j b = 1 / 2 - 1 / √12 := by
  unfold singularParamY; rfl

/-- Membership `singularParamY ∈ paramSpaceY 2`. -/
theorem singularParamY_mem_paramSpaceY : singularParamY ∈ paramSpaceY 2 :=
  (mem_paramSpaceY_iff 2 _).mpr fun _ _ ↦ by
    rw [singularParamY_apply, Set.mem_Icc]
    have hgt2 : (2 : ℝ) < √12 := by rw [Real.lt_sqrt zero_le_two]; norm_num
    have hlt_half : 1 / √12 < 1 / 2 :=
      (div_lt_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
    exact ⟨by linarith, by linarith [show (0 : ℝ) < 1 / √12 by positivity]⟩

/-- At `singularParamY ∈ paramSpaceY 2`, every squared amplitude vanishes so
`∑_{β ∈ ℬ} a_β([y₀])² = 0`. -/
theorem sum_fullAmplitude_sq_singularParamY :
    ∑ β : SpectralGrid 2,
      fullAmplitude unitTriangularDensity vanishingModFactor singularParamY β ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  have hzero : 1 + √12 * (1 / 2 - 1 / √12 - 1 / 2) = 0 := by
    have : (√12 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp; ring
  rw [fullAmplitude_def, halfAmplitude_def, vanishingModFactor_apply, Fin.prod_univ_three]
  simp only [singularParamY_apply]; rw [hzero]; ring

/-- At `singularParamY ∈ paramSpaceY 2`, `∑_{β ∈ ℬ} χ̃_β^Δ([y₀]) = 0 ≠ 1`. -/
theorem sum_perturbedSampleWeight_singularParamY :
    ∑ β : SpectralGrid 2,
      perturbedSampleWeight unitTriangularDensity vanishingModFactor singularParamY β = 0 := by
  simp only [perturbedSampleWeight_def, sum_fullAmplitude_sq_singularParamY, inv_zero, mul_zero,
    Finset.sum_const_zero]

/-- No function continuous on `paramSpaceY 2` satisfies the un-totalized defining ratio relation
`w([y]) ∑_{β'} a_{β'}([y])² = a_{(0,0,0)}([y])²` on the non-vanishing locus in `paramSpaceY 2`,
demonstrating a genuine two-path limit discontinuity (`1 / 8` vs `0`) at `singularParamY`. -/
theorem not_exists_continuousOn_ratio_vanishingModFactor :
    ¬ ∃ w : Matrix (Fin 3) (Fin 2) ℝ → ℝ,
      ContinuousOn w (paramSpaceY 2) ∧
      ∀ y ∈ paramSpaceY 2,
        (∑ β' : SpectralGrid 2,
          fullAmplitude unitTriangularDensity vanishingModFactor y β' ^ 2) ≠ 0 →
        w y * ∑ β' : SpectralGrid 2,
          fullAmplitude unitTriangularDensity vanishingModFactor y β' ^ 2 =
          fullAmplitude unitTriangularDensity vanishingModFactor y (fun _ ↦ 0) ^ 2 := by
  rintro ⟨w, hw_cont, hw_eq⟩
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 4)
  let ySeq : Fin 2 → ℕ → Matrix (Fin 3) (Fin 2) ℝ :=
    fun b₀ n _ b ↦ if b = b₀ then singularParamY 0 0 + t n else singularParamY 0 0
  have ht_pos : ∀ n : ℕ, 0 < t n := fun _ ↦ by dsimp [t]; positivity
  have ht_le : ∀ n : ℕ, t n ≤ 1 / 4 := fun n ↦ by
    dsimp [t]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hy0_mem := (mem_paramSpaceY_iff 2 singularParamY).mp singularParamY_mem_paramSpaceY 0 0
  have hy0_lt : singularParamY 0 0 < 1 / 2 := by
    rw [singularParamY_apply]; linarith [show (0 : ℝ) < 1 / √12 by positivity]
  have hy_mem : ∀ (b₀ : Fin 2) (n : ℕ), ySeq b₀ n ∈ paramSpaceY 2 := fun b₀ n ↦
    (mem_paramSpaceY_iff 2 _).mpr fun _ _ ↦ by
      dsimp [ySeq]
      split_ifs <;> exact ⟨by linarith [hy0_mem.1, ht_pos n], by linarith [hy0_lt, ht_le n]⟩
  have ht_tend : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hy_tend : ∀ b₀ : Fin 2, Tendsto (ySeq b₀) atTop (𝓝 singularParamY) := fun b₀ ↦
    tendsto_pi_nhds.mpr fun _ ↦ tendsto_pi_nhds.mpr fun b ↦ by
      dsimp [ySeq]; split_ifs
      · simpa [singularParamY_apply] using tendsto_const_nhds.add ht_tend
      · simp [singularParamY_apply]
  have hzero_base : 1 + √12 * (singularParamY 0 0 - 1 / 2) = 0 := by
    rw [singularParamY_apply]
    have : (√12 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp; ring
  have hfac_pos : ∀ (b₀ : Fin 2) (n : ℕ), 0 < 1 + √12 * (ySeq b₀ n 0 b₀ - 1 / 2) := fun b₀ n ↦ by
    dsimp [ySeq]; simp only [↓reduceIte, singularParamY_apply]
    have : (√12 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [show 1 + √12 * (1 / 2 - 1 / √12 + t n - 1 / 2) = √12 * t n by field_simp; ring]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (ht_pos n)
  have hw_pos_b : ∀ b₀ : Fin 2,
      0 < unitSampleWeight unitTriangularDensity 2 (embedHalfGrid (fun _ ↦ b₀)) := fun b₀ ↦ by
    fin_cases b₀ <;>
      · rw [unitSampleWeight_def, unitTriangularDensity_apply, Fin.prod_univ_three]
        simp only [unitGridPoint_apply, embedHalfGrid_def, unitGridCoord_def]; norm_num
  have hfold0 : foldToHalfGrid (νh := 2) (fun _ ↦ 0) = fun _ ↦ 0 := by
    ext j; simp [foldToHalfGrid_apply]
  have hfold1 : foldToHalfGrid (νh := 2) (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext j; simp [foldToHalfGrid_apply]
  have hwA_val : ∀ n : ℕ, w (ySeq 0 n) = 1 / 8 := fun n ↦ by
    let a0 : ℝ := halfAmplitude unitTriangularDensity vanishingModFactor (ySeq 0 n) (fun _ ↦ 0)
    have ha0_pos : 0 < a0 := by
      dsimp [a0]; rw [halfAmplitude_def, vanishingModFactor_apply, Fin.prod_univ_three]
      exact mul_pos (Real.sqrt_pos.mpr (hw_pos_b 0))
        (mul_pos (mul_pos (hfac_pos 0 n) (hfac_pos 0 n)) (hfac_pos 0 n))
    have hfull_A : ∀ β : SpectralGrid 2,
        fullAmplitude unitTriangularDensity vanishingModFactor (ySeq 0 n) β ^ 2 =
          if foldToHalfGrid β = (fun _ ↦ 0) then a0 ^ 2 else 0 := fun β ↦ by
      rw [fullAmplitude_def]; split_ifs with hfold
      · rw [hfold]
      · have hex : ∃ j : Fin 3, foldToHalfGrid β j ≠ 0 := by
          by_contra hall; push Not at hall; exact hfold (funext hall)
        rcases hex with ⟨j, hj⟩
        have hq0 : vanishingModFactor (foldToHalfGrid β) (ySeq 0 n) = 0 := by
          rw [vanishingModFactor_apply]; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
          dsimp [ySeq]; simp only [hj, ↓reduceIte]; exact hzero_base
        rw [halfAmplitude_def, hq0, mul_zero]; ring
    have hsum_A : ∑ β' : SpectralGrid 2,
        fullAmplitude unitTriangularDensity vanishingModFactor (ySeq 0 n) β' ^ 2 = 8 * a0 ^ 2 := by
      have hite : (∑ β : SpectralGrid 2,
          fullAmplitude unitTriangularDensity vanishingModFactor (ySeq 0 n) β ^ 2) =
          a0 ^ 2 * ∑ β : Fin 3 → Fin 4,
            ∏ j : Fin 3, (if foldToHalfIndex (νh := 2) (β j) = 0 then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [hfull_A]
        by_cases h : foldToHalfGrid β = fun _ ↦ 0
        · have hj : ∀ j : Fin 3, foldToHalfIndex (νh := 2) (β j) = 0 := fun j ↦ by
            simpa [foldToHalfGrid_apply] using congrFun h j
          simp [h, hj]
        · have hex : ∃ j : Fin 3, foldToHalfIndex (νh := 2) (β j) ≠ 0 := by
            by_contra hall; push Not at hall
            exact h (funext fun j ↦ by simpa [foldToHalfGrid_apply] using hall j)
          rcases hex with ⟨j, hj⟩
          have hprod0 : (∏ i : Fin 3,
              if foldToHalfIndex (νh := 2) (β i) = 0 then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
          simp [h, hprod0]
      rw [hite, ← Fintype.prod_sum (fun _ : Fin 3 ↦ fun b : Fin 4 ↦
        if foldToHalfIndex (νh := 2) b = 0 then (1 : ℝ) else 0), Fin.prod_univ_three]
      have h1d : (∑ b : Fin 4, if foldToHalfIndex (νh := 2) b = 0 then (1 : ℝ) else 0) = 2 := by
        rw [Fin.sum_univ_four]; simp [foldToHalfIndex_def]; norm_num
      rw [h1d]; ring
    have hrel := hw_eq (ySeq 0 n) (hy_mem 0 n) (by rw [hsum_A]; positivity)
    have htop : fullAmplitude unitTriangularDensity vanishingModFactor (ySeq 0 n)
        (fun _ ↦ 0) ^ 2 = a0 ^ 2 := by rw [hfull_A]; simp [hfold0]
    rw [hsum_A, htop] at hrel
    nlinarith [sq_pos_of_pos ha0_pos]
  have hwB_val : ∀ n : ℕ, w (ySeq 1 n) = 0 := fun n ↦ by
    have hsum_pos : 0 < ∑ β' : SpectralGrid 2,
        fullAmplitude unitTriangularDensity vanishingModFactor (ySeq 1 n) β' ^ 2 := by
      refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨fun _ ↦ 1, Finset.mem_univ _, ?_⟩
      rw [fullAmplitude_def, hfold1, halfAmplitude_def, vanishingModFactor_apply,
        Fin.prod_univ_three]
      exact sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr (hw_pos_b 1))
        (mul_pos (mul_pos (hfac_pos 1 n) (hfac_pos 1 n)) (hfac_pos 1 n)))
    have htop0 : fullAmplitude unitTriangularDensity vanishingModFactor (ySeq 1 n)
        (fun _ ↦ 0) ^ 2 = 0 := by
      have hq0 : vanishingModFactor (fun _ ↦ 0) (ySeq 1 n) = 0 := by
        rw [vanishingModFactor_apply]; refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 3)) ?_
        change 1 + √12 * ((if (0 : Fin 2) = 1 then singularParamY 0 0 + t n
          else singularParamY 0 0) - 1 / 2) = 0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), hzero_base]
      rw [fullAmplitude_def, hfold0, halfAmplitude_def, hq0, mul_zero]; ring
    have hrel := hw_eq (ySeq 1 n) (hy_mem 1 n) hsum_pos.ne'
    rw [htop0] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right hsum_pos.ne'
  have hcwa := hw_cont.continuousWithinAt singularParamY_mem_paramSpaceY
  have heqA : w singularParamY = 1 / 8 := tendsto_nhds_unique
    (hcwa.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hy_tend 0,
      Filter.Eventually.of_forall (hy_mem 0)⟩))
    (Tendsto.congr (fun n ↦ (hwA_val n).symm) tendsto_const_nhds)
  have heqB : w singularParamY = 0 := tendsto_nhds_unique
    (hcwa.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hy_tend 1,
      Filter.Eventually.of_forall (hy_mem 1)⟩))
    (Tendsto.congr (fun n ↦ (hwB_val n).symm) tendsto_const_nhds)
  linarith

/-- Discontinuity of `perturbedSampleWeight` on `paramSpaceY 2` for `vanishingModFactor`. -/
theorem not_continuousOn_perturbedSampleWeight_vanishingModFactor :
    ¬ ContinuousOn
      (fun y ↦ perturbedSampleWeight unitTriangularDensity vanishingModFactor y (fun _ ↦ 0))
      (paramSpaceY 2) := fun hcont ↦
  not_exists_continuousOn_ratio_vanishingModFactor
    ⟨fun y ↦ perturbedSampleWeight unitTriangularDensity vanishingModFactor y (fun _ ↦ 0),
      hcont, fun y _ hne ↦ by
        dsimp only; rw [perturbedSampleWeight_def, mul_assoc, inv_mul_cancel₀ hne, mul_one]⟩

end Papers.arxiv_2106_07706

end
