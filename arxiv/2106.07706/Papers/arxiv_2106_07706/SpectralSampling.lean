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

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Papers.arxiv_2106_07706.Defs

/-!
# Spectral Discretization and Uncertain Spectrum Carriers

This module defines the spectral support boxes, quadrant-symmetric spectral density admissibility
conditions, finite midpoint sampling grids, discretized spectral measures, dimensionless and
uncertain spectral measure parameterizations, and deterministic spectral synthesis map for
Sections 3 and 4 of Christian Soize, *Stochastic elliptic operators defined by non-gaussian random
fields with uncertain spectrum* (`arXiv:2106.07706v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07706.spectralOpenBox`, `Papers.arxiv_2106_07706.spectralClosedBox`,
  `Papers.arxiv_2106_07706.quadrantFlip`, `Papers.arxiv_2106_07706.spectralCorrelation`,
  `Papers.arxiv_2106_07706.spatialCorrelationLength`,
  `Papers.arxiv_2106_07706.IsAdmissibleSpectralDensity`: Section 3.1 spectral density domain,
  quadrant symmetry, spatial correlation function, and admissibility structure.
* `Papers.arxiv_2106_07706.SpectralGrid`, `Papers.arxiv_2106_07706.HalfSpectralGrid`,
  `Papers.arxiv_2106_07706.spectralGridPoint`, `Papers.arxiv_2106_07706.spectralSampleWeight`,
  `Papers.arxiv_2106_07706.spectralSampleMass`,
  `Papers.arxiv_2106_07706.spectralFiniteMeasure`,
  `Papers.arxiv_2106_07706.discretizedSpectralMeasure`: Section 3.2 midpoint spectral sampling
  and finite spectral measures.
* `Papers.arxiv_2106_07706.dimensionlessDensity`,
  `Papers.arxiv_2106_07706.dimensionlessDiscretizedMeasure`,
  `Papers.arxiv_2106_07706.paramSpaceY`, `Papers.arxiv_2106_07706.nominalParamY`,
  `Papers.arxiv_2106_07706.perturbedSampleWeight`,
  `Papers.arxiv_2106_07706.perturbedDimensionlessMeasure`: Section 3.3 dimensionless scaling and
  uncertain spectral measure parameterization.
* `Papers.arxiv_2106_07706.paramSpaceW`, `Papers.arxiv_2106_07706.SpectrumParam`,
  `Papers.arxiv_2106_07706.paramSpaceS`, `Papers.arxiv_2106_07706.paramSpaceZ`,
  `Papers.arxiv_2106_07706.paramSpacePhi`, `Papers.arxiv_2106_07706.rayleighAmplitude`,
  `Papers.arxiv_2106_07706.gaussianSynthesisMap`:
  Section 3.4 spectrum and amplitude/phase parameter spaces and Gaussian spectral synthesis
  representation.
* `Papers.arxiv_2106_07706.XiCoord`, `Papers.arxiv_2106_07706.paramSpaceXi`,
  `Papers.arxiv_2106_07706.detUnitMatrixField`,
  `Papers.arxiv_2106_07706.detElasticityMatrix`,
  `Papers.arxiv_2106_07706.detGammaBoundC`,
  `Papers.arxiv_2106_07706.detGammaBoundElasticity`,
  `Papers.arxiv_2106_07706.coercivityConst`:
  Sections 4–5 deterministic matrix field mappings, Frobenius/coercivity bounds, and finite-noise
  coordinate space.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`):
  `\label{eq:eq19}`,
  `\label{eq:eq58}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes in
downstream proof modules.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

/-- Open spectral box `𝕂 = ∏_{j=1}³ (-K_j, K_j)` in `ℝ³`. -/
def spectralOpenBox (K : Fin 3 → ℝ) : Set Space3 :=
  {k : Space3 | ∀ j : Fin 3, k j ∈ Ioo (-K j) (K j)}

theorem spectralOpenBox_def (K : Fin 3 → ℝ) :
    spectralOpenBox K = {k : Space3 | ∀ j : Fin 3, k j ∈ Ioo (-K j) (K j)} := by
  unfold spectralOpenBox; rfl

@[simp]
theorem mem_spectralOpenBox_iff (K : Fin 3 → ℝ) (k : Space3) :
    k ∈ spectralOpenBox K ↔ ∀ j : Fin 3, k j ∈ Ioo (-K j) (K j) := by
  unfold spectralOpenBox; rfl

/-- Compact spectral box `𝕂̅ = ∏_{j=1}³ [-K_j, K_j]` in `ℝ³`. -/
def spectralClosedBox (K : Fin 3 → ℝ) : Set Space3 :=
  {k : Space3 | ∀ j : Fin 3, k j ∈ Icc (-K j) (K j)}

theorem spectralClosedBox_def (K : Fin 3 → ℝ) :
    spectralClosedBox K = {k : Space3 | ∀ j : Fin 3, k j ∈ Icc (-K j) (K j)} := by
  unfold spectralClosedBox; rfl

@[simp]
theorem mem_spectralClosedBox_iff (K : Fin 3 → ℝ) (k : Space3) :
    k ∈ spectralClosedBox K ↔ ∀ j : Fin 3, k j ∈ Icc (-K j) (K j) := by
  unfold spectralClosedBox; rfl

/-- Coordinate sign-flip `k_{{-j}}` replacing component `k_j` by `-k_j`. -/
def quadrantFlip (j : Fin 3) (k : Space3) : Space3 :=
  WithLp.toLp 2 (Function.update k.ofLp j (-k j))

theorem quadrantFlip_def (j : Fin 3) (k : Space3) :
    quadrantFlip j k = WithLp.toLp 2 (Function.update k.ofLp j (-k j)) := by
  unfold quadrantFlip; rfl

@[simp]
theorem quadrantFlip_apply_self (j : Fin 3) (k : Space3) :
    quadrantFlip j k j = -k j := by
  simp [quadrantFlip]

@[simp]
theorem quadrantFlip_apply_ne {j i : Fin 3} (h : i ≠ j) (k : Space3) :
    quadrantFlip j k i = k i := by
  simp [quadrantFlip, h]

/-- Spatial correlation function `ρ_G(ζ) = ∫_{ℝ³} cos(k · ζ) s(k) dk`. -/
def spectralCorrelation (s : Space3 → ℝ) (ζ : Space3) : ℝ :=
  ∫ k : Space3, Real.cos (inner ℝ k ζ) * s k

theorem spectralCorrelation_def (s : Space3 → ℝ) (ζ : Space3) :
    spectralCorrelation s ζ = ∫ k : Space3, Real.cos (inner ℝ k ζ) * s k := by
  unfold spectralCorrelation; rfl

/-- Spatial correlation length `L_{cj} = ∫_0^∞ |ρ_G(0, …, ζ_j, …, 0)| dζ_j`. -/
def spatialCorrelationLength (s : Space3 → ℝ) (j : Fin 3) : ℝ :=
  ∫ ζ in Ioi (0 : ℝ), |spectralCorrelation s (ζ • EuclideanSpace.single j (1 : ℝ))|

theorem spatialCorrelationLength_def (s : Space3 → ℝ) (j : Fin 3) :
    spatialCorrelationLength s j =
      ∫ ζ in Ioi (0 : ℝ), |spectralCorrelation s (ζ • EuclideanSpace.single j (1 : ℝ))| := by
  unfold spatialCorrelationLength; rfl

/-- Admissibility hypotheses on a continuous, quadrant-symmetric, compactly supported spectral
density function `s` on `ℝ³` with unit total integral and integrable directional correlations. -/
structure IsAdmissibleSpectralDensity (Kmin Kmax K : Fin 3 → ℝ) (s : Space3 → ℝ) : Prop where
  /-- Strictly positive lower spectral support bounds `0 < K_j^min`. -/
  kMin_pos : ∀ j : Fin 3, 0 < Kmin j
  /-- Strict ordering `K_j^min < K_j^max`. -/
  kMin_lt_kMax : ∀ j : Fin 3, Kmin j < Kmax j
  /-- Spectral cutoffs `K_j ∈ [K_j^min, K_j^max]`. -/
  k_mem : ∀ j : Fin 3, K j ∈ Icc (Kmin j) (Kmax j)
  /-- Nonnegativity `s(k) ≥ 0`. -/
  nonneg : ∀ k : Space3, 0 ≤ s k
  /-- Continuity of `s` on `ℝ³`. -/
  continuous_s : Continuous s
  /-- Topological support `supp s = 𝕂̅`. -/
  tsupport_eq : closure (Function.support s) = spectralClosedBox K
  /-- Unit total mass `∫_{ℝ³} s(k) dk = 1`. -/
  integral_eq_one : ∫ k : Space3, s k = 1
  /-- Quadrant symmetry `s(k_{{-j}}) = s(k)` for `j = 1, 2, 3`. -/
  quadrant_symm : ∀ (j : Fin 3) (k : Space3), s (quadrantFlip j k) = s k
  /-- Integrability of directional correlations ensuring finite `L_{cj}`. -/
  integrable_corr : ∀ j : Fin 3,
    IntegrableOn (fun ζ : ℝ ↦ |spectralCorrelation s (ζ • EuclideanSpace.single j (1 : ℝ))|)
      (Ioi 0)

/-- Finite 3D spectral sampling index set `ℬ = {0, …, 2 ν̂_s - 1}³` for even `ν_s = 2 ν̂_s`. -/
abbrev SpectralGrid (νh : ℕ) : Type := Fin 3 → Fin (2 * νh)

/-- Positive-octant half-grid `ℬ̂ = {0, …, ν̂_s - 1}³` of size `ν̂ = ν̂_s³ = ν / 8`. -/
abbrev HalfSpectralGrid (νh : ℕ) : Type := Fin 3 → Fin νh

/-- Coordinate sampling step `Δ_j = 2 K_j / ν_s` with `ν_s = 2 ν̂_s`. -/
def spectralStep (K : Fin 3 → ℝ) (νh : ℕ) (j : Fin 3) : ℝ :=
  2 * K j / (2 * (νh : ℝ))

theorem spectralStep_def (K : Fin 3 → ℝ) (νh : ℕ) (j : Fin 3) :
    spectralStep K νh j = 2 * K j / (2 * (νh : ℝ)) := by
  unfold spectralStep; rfl

/-- Sampling cell volume `Δ = Δ₁ Δ₂ Δ₃`. -/
def spectralStepVol (K : Fin 3 → ℝ) (νh : ℕ) : ℝ :=
  ∏ j : Fin 3, spectralStep K νh j

theorem spectralStepVol_def (K : Fin 3 → ℝ) (νh : ℕ) :
    spectralStepVol K νh = ∏ j : Fin 3, spectralStep K νh j := by
  unfold spectralStepVol; rfl

/-- Dimensionless midpoint sampling coordinate `τ_{β_j} = -1 + (β_j + 1/2) (2 / ν_s)` for
`0`-indexed `β_j : Fin (2 * νh)`. -/
def unitGridCoord (νh : ℕ) (b : Fin (2 * νh)) : ℝ :=
  -1 + ((b.1 : ℝ) + 1 / 2) * (2 / (2 * (νh : ℝ)))

theorem unitGridCoord_def (νh : ℕ) (b : Fin (2 * νh)) :
    unitGridCoord νh b = -1 + ((b.1 : ℝ) + 1 / 2) * (2 / (2 * (νh : ℝ))) := by
  unfold unitGridCoord; rfl

/-- Dimensionless spectral sampling point `τ_β ∈ [-1, 1]³`. -/
def unitGridPoint (νh : ℕ) (β : SpectralGrid νh) : Space3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦ unitGridCoord νh (β j)

theorem unitGridPoint_def (νh : ℕ) (β : SpectralGrid νh) :
    unitGridPoint νh β = WithLp.toLp 2 fun j : Fin 3 ↦ unitGridCoord νh (β j) := by
  unfold unitGridPoint; rfl

@[simp]
theorem unitGridPoint_apply (νh : ℕ) (β : SpectralGrid νh) (j : Fin 3) :
    unitGridPoint νh β j = unitGridCoord νh (β j) := by
  unfold unitGridPoint; rfl

/-- Physical spectral sampling point `k_β = (-K_j + (β_j + 1/2) Δ_j)_{j=1..3}`. -/
def spectralGridPoint (K : Fin 3 → ℝ) (νh : ℕ) (β : SpectralGrid νh) : Space3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦ -K j + ((β j).1 + 1 / 2 : ℝ) * spectralStep K νh j

theorem spectralGridPoint_def (K : Fin 3 → ℝ) (νh : ℕ) (β : SpectralGrid νh) :
    spectralGridPoint K νh β =
      WithLp.toLp 2 fun j : Fin 3 ↦ -K j + ((β j).1 + 1 / 2 : ℝ) * spectralStep K νh j := by
  unfold spectralGridPoint; rfl

@[simp]
theorem spectralGridPoint_apply (K : Fin 3 → ℝ) (νh : ℕ) (β : SpectralGrid νh) (j : Fin 3) :
    spectralGridPoint K νh β j = -K j + ((β j).1 + 1 / 2 : ℝ) * spectralStep K νh j := by
  unfold spectralGridPoint; rfl

/-- Discretized spectral weight `s_β^Δ = Δ s(k_β)`. -/
def spectralSampleWeight (K : Fin 3 → ℝ) (s : Space3 → ℝ) (νh : ℕ) (β : SpectralGrid νh) : ℝ :=
  spectralStepVol K νh * s (spectralGridPoint K νh β)

theorem spectralSampleWeight_def (K : Fin 3 → ℝ) (s : Space3 → ℝ) (νh : ℕ)
    (β : SpectralGrid νh) :
    spectralSampleWeight K s νh β = spectralStepVol K νh * s (spectralGridPoint K νh β) := by
  unfold spectralSampleWeight; rfl

/-- Total mass `η_ν = ∑_{β ∈ ℬ} s_β^Δ` of the discretized spectral measure. -/
def spectralSampleMass (K : Fin 3 → ℝ) (s : Space3 → ℝ) (νh : ℕ) : ℝ :=
  ∑ β : SpectralGrid νh, spectralSampleWeight K s νh β

theorem spectralSampleMass_def (K : Fin 3 → ℝ) (s : Space3 → ℝ) (νh : ℕ) :
    spectralSampleMass K s νh = ∑ β : SpectralGrid νh, spectralSampleWeight K s νh β := by
  unfold spectralSampleMass; rfl

/-- Point mass `δ_x` packaged as a `FiniteMeasure`. -/
def diracFiniteMeasure {Ω : Type*} [MeasurableSpace Ω] (x : Ω) : FiniteMeasure Ω :=
  ⟨Measure.dirac x, inferInstance⟩

@[simp]
theorem diracFiniteMeasure_toMeasure {Ω : Type*} [MeasurableSpace Ω] (x : Ω) :
    (diracFiniteMeasure x : Measure Ω) = Measure.dirac x := by
  unfold diracFiniteMeasure; rfl

/-- Continuous spectral finite measure `m_G(dk) = s(k) dk` on `ℝ³`. -/
def spectralFiniteMeasure (s : Space3 → ℝ) (hs : Integrable s volume) : FiniteMeasure Space3 :=
  ⟨volume.withDensity (fun k ↦ ENNReal.ofReal (s k)),
    isFiniteMeasure_withDensity_ofReal hs.hasFiniteIntegral⟩

@[simp]
theorem spectralFiniteMeasure_toMeasure (s : Space3 → ℝ) (hs : Integrable s volume) :
    (spectralFiniteMeasure s hs : Measure Space3) =
      volume.withDensity (fun k ↦ ENNReal.ofReal (s k)) := by
  unfold spectralFiniteMeasure; rfl

/-- Discretized spectral finite measure `m_G^ν = ∑_{β ∈ ℬ} s_β^Δ δ_{k_β}`. -/
def discretizedSpectralMeasure (K : Fin 3 → ℝ) (s : Space3 → ℝ) (νh : ℕ) :
    FiniteMeasure Space3 :=
  ∑ β : SpectralGrid νh,
    Real.toNNReal (spectralSampleWeight K s νh β) •
      diracFiniteMeasure (spectralGridPoint K νh β)

theorem discretizedSpectralMeasure_def (K : Fin 3 → ℝ) (s : Space3 → ℝ) (νh : ℕ) :
    discretizedSpectralMeasure K s νh =
      ∑ β : SpectralGrid νh,
        Real.toNNReal (spectralSampleWeight K s νh β) •
          diracFiniteMeasure (spectralGridPoint K νh β) := by
  unfold discretizedSpectralMeasure; rfl

/-- Dimensionless spectral density `χ(τ) = K₁ K₂ K₃ s(K₁ τ₁, K₂ τ₂, K₃ τ₃)`. -/
def dimensionlessDensity (K : Fin 3 → ℝ) (s : Space3 → ℝ) (τ : Space3) : ℝ :=
  (∏ j : Fin 3, K j) * s (WithLp.toLp 2 fun j : Fin 3 ↦ K j * τ j)

theorem dimensionlessDensity_def (K : Fin 3 → ℝ) (s : Space3 → ℝ) (τ : Space3) :
    dimensionlessDensity K s τ =
      (∏ j : Fin 3, K j) * s (WithLp.toLp 2 fun j : Fin 3 ↦ K j * τ j) := by
  unfold dimensionlessDensity; rfl

@[simp]
theorem dimensionlessDensity_apply (K : Fin 3 → ℝ) (s : Space3 → ℝ) (τ : Space3) :
    dimensionlessDensity K s τ =
      (∏ j : Fin 3, K j) * s (WithLp.toLp 2 fun j : Fin 3 ↦ K j * τ j) := by
  unfold dimensionlessDensity; rfl

/-- Dimensionless discretized spectral weight `χ_β^Δ = (2 / ν_s)³ χ(τ_β)`. -/
def unitSampleWeight (χ : Space3 → ℝ) (νh : ℕ) (β : SpectralGrid νh) : ℝ :=
  (2 / (2 * (νh : ℝ))) ^ 3 * χ (unitGridPoint νh β)

theorem unitSampleWeight_def (χ : Space3 → ℝ) (νh : ℕ) (β : SpectralGrid νh) :
    unitSampleWeight χ νh β = (2 / (2 * (νh : ℝ))) ^ 3 * χ (unitGridPoint νh β) := by
  unfold unitSampleWeight; rfl

/-- Dimensionless discretized spectral measure `μ_G^ν = ∑_{β ∈ ℬ} χ_β^Δ δ_{τ_β}`. -/
def dimensionlessDiscretizedMeasure (χ : Space3 → ℝ) (νh : ℕ) : FiniteMeasure Space3 :=
  ∑ β : SpectralGrid νh,
    Real.toNNReal (unitSampleWeight χ νh β) • diracFiniteMeasure (unitGridPoint νh β)

theorem dimensionlessDiscretizedMeasure_def (χ : Space3 → ℝ) (νh : ℕ) :
    dimensionlessDiscretizedMeasure χ νh =
      ∑ β : SpectralGrid νh,
        Real.toNNReal (unitSampleWeight χ νh β) • diracFiniteMeasure (unitGridPoint νh β) := by
  unfold dimensionlessDiscretizedMeasure; rfl

/-- Compact parameter cube `𝒞_y = {[y] ∈ 𝕄_{3, ν̂_s} | [y]_{j, β̂} ∈ [0, 1]}`. -/
def paramSpaceY (νh : ℕ) : Set (Matrix (Fin 3) (Fin νh) ℝ) :=
  {y | ∀ (j : Fin 3) (b : Fin νh), y j b ∈ Icc (0 : ℝ) 1}

theorem paramSpaceY_def (νh : ℕ) :
    paramSpaceY νh = {y | ∀ (j : Fin 3) (b : Fin νh), y j b ∈ Icc (0 : ℝ) 1} := by
  unfold paramSpaceY; rfl

@[simp]
theorem mem_paramSpaceY_iff (νh : ℕ) (y : Matrix (Fin 3) (Fin νh) ℝ) :
    y ∈ paramSpaceY νh ↔ ∀ (j : Fin 3) (b : Fin νh), y j b ∈ Icc (0 : ℝ) 1 := by
  unfold paramSpaceY; rfl

/-- Nominal midpoint matrix `[y̲] ∈ 𝒞_y` with `[y̲]_{j, β̂} = 1 / 2`. -/
def nominalParamY (νh : ℕ) : Matrix (Fin 3) (Fin νh) ℝ :=
  fun _ _ ↦ 1 / 2

theorem nominalParamY_def (νh : ℕ) : nominalParamY νh = fun _ _ ↦ 1 / 2 := by
  unfold nominalParamY; rfl

@[simp]
theorem nominalParamY_apply (νh : ℕ) (j : Fin 3) (b : Fin νh) :
    nominalParamY νh j b = 1 / 2 := by
  unfold nominalParamY; rfl

/-- Reflection map folding `{0, …, 2 ν̂_s - 1}` onto `{0, …, ν̂_s - 1}` via
`b ↦ b` for `b < ν̂_s` and `b ↦ 2 ν̂_s - 1 - b` for `b ≥ ν̂_s`. -/
def foldToHalfIndex {νh : ℕ} (b : Fin (2 * νh)) : Fin νh :=
  if hb : b.1 < νh then ⟨b.1, hb⟩ else ⟨2 * νh - 1 - b.1, by omega⟩

theorem foldToHalfIndex_def {νh : ℕ} (b : Fin (2 * νh)) :
    foldToHalfIndex b =
      if hb : b.1 < νh then ⟨b.1, hb⟩ else ⟨2 * νh - 1 - b.1, by omega⟩ := by
  unfold foldToHalfIndex; rfl

@[simp]
theorem foldToHalfIndex_of_lt {νh : ℕ} (b : Fin (2 * νh)) (hb : b.1 < νh) :
    foldToHalfIndex b = ⟨b.1, hb⟩ := by
  simp [foldToHalfIndex, hb]

@[simp]
theorem foldToHalfIndex_rev {νh : ℕ} (b : Fin (2 * νh)) :
    foldToHalfIndex (Fin.rev b) = foldToHalfIndex b := by
  have hrev : (Fin.rev b).1 = 2 * νh - (b.1 + 1) := Fin.val_rev b
  ext
  dsimp only [foldToHalfIndex]
  split_ifs <;> dsimp <;> omega

/-- Quadrant-symmetry folding `ℬ → ℬ̂`. -/
def foldToHalfGrid {νh : ℕ} (β : SpectralGrid νh) : HalfSpectralGrid νh :=
  fun j ↦ foldToHalfIndex (β j)

theorem foldToHalfGrid_def {νh : ℕ} (β : SpectralGrid νh) :
    foldToHalfGrid β = fun j ↦ foldToHalfIndex (β j) := by
  unfold foldToHalfGrid; rfl

@[simp]
theorem foldToHalfGrid_apply {νh : ℕ} (β : SpectralGrid νh) (j : Fin 3) :
    foldToHalfGrid β j = foldToHalfIndex (β j) := by
  unfold foldToHalfGrid; rfl

/-- Inclusion `ℬ̂ ↪ ℬ` sending each coordinate `b < ν̂_s` to `b < 2 ν̂_s`. -/
def embedHalfGrid {νh : ℕ} (βh : HalfSpectralGrid νh) : SpectralGrid νh :=
  fun j ↦ ⟨(βh j).1, by omega⟩

theorem embedHalfGrid_def {νh : ℕ} (βh : HalfSpectralGrid νh) :
    embedHalfGrid βh = fun j ↦ ⟨(βh j).1, by omega⟩ := by
  unfold embedHalfGrid; rfl

@[simp]
theorem foldToHalfGrid_embedHalfGrid {νh : ℕ} (βh : HalfSpectralGrid νh) :
    foldToHalfGrid (embedHalfGrid βh) = βh := by
  ext j
  simp [embedHalfGrid, foldToHalfIndex, (βh j).2]

/-- Half-grid spectral amplitude `a_{β̂}([y]) = √(χ_{β̂}^Δ) q_{β̂}([y])`. -/
def halfAmplitude {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (βh : HalfSpectralGrid νh) : ℝ :=
  √(unitSampleWeight χ νh (embedHalfGrid βh)) * q βh y

theorem halfAmplitude_def {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (βh : HalfSpectralGrid νh) :
    halfAmplitude χ q y βh = √(unitSampleWeight χ νh (embedHalfGrid βh)) * q βh y := by
  unfold halfAmplitude; rfl

/-- Quadrant-symmetrized spectral amplitude `a_β([y])` on the full grid `ℬ`. -/
def fullAmplitude {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (β : SpectralGrid νh) : ℝ :=
  halfAmplitude χ q y (foldToHalfGrid β)

theorem fullAmplitude_def {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (β : SpectralGrid νh) :
    fullAmplitude χ q y β = halfAmplitude χ q y (foldToHalfGrid β) := by
  unfold fullAmplitude; rfl

/-- Normalized parameterized spectral weight
`χ̃_β^Δ([y]) = a_β([y])² (∑_{β' ∈ ℬ} a_{β'}([y])²)⁻¹`. -/
def perturbedSampleWeight {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (β : SpectralGrid νh) : ℝ :=
  fullAmplitude χ q y β ^ 2 * (∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)⁻¹

theorem perturbedSampleWeight_def {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (β : SpectralGrid νh) :
    perturbedSampleWeight χ q y β =
      fullAmplitude χ q y β ^ 2 * (∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)⁻¹ := by
  unfold perturbedSampleWeight; rfl

/-- Parameterized dimensionless spectral measure
`μ̃_G^ν(dτ; [y]) = ∑_{β ∈ ℬ} χ̃_β^Δ([y]) δ_{τ_β}`. -/
def perturbedDimensionlessMeasure {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) : FiniteMeasure Space3 :=
  ∑ β : SpectralGrid νh,
    Real.toNNReal (perturbedSampleWeight χ q y β) • diracFiniteMeasure (unitGridPoint νh β)

theorem perturbedDimensionlessMeasure_def {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) :
    perturbedDimensionlessMeasure χ q y =
      ∑ β : SpectralGrid νh,
        Real.toNNReal (perturbedSampleWeight χ q y β) •
          diracFiniteMeasure (unitGridPoint νh β) := by
  unfold perturbedDimensionlessMeasure; rfl

/-- Compact parameter box `𝒞_w = {w ∈ ℝ³ | w_j ∈ [w_j^min, w_j^max]}`. -/
def paramSpaceW (wMin wMax : Fin 3 → ℝ) : Set Space3 :=
  {w : Space3 | ∀ j : Fin 3, w j ∈ Icc (wMin j) (wMax j)}

theorem paramSpaceW_def (wMin wMax : Fin 3 → ℝ) :
    paramSpaceW wMin wMax = {w : Space3 | ∀ j : Fin 3, w j ∈ Icc (wMin j) (wMax j)} := by
  unfold paramSpaceW; rfl

@[simp]
theorem mem_paramSpaceW_iff (wMin wMax : Fin 3 → ℝ) (w : Space3) :
    w ∈ paramSpaceW wMin wMax ↔ ∀ j : Fin 3, w j ∈ Icc (wMin j) (wMax j) := by
  unfold paramSpaceW; rfl

/-- Spectrum parameter pair `S = (w, [y]) ∈ ℝ³ × 𝕄_{3, ν̂_s}`. -/
abbrev SpectrumParam (νh : ℕ) : Type := Space3 × Matrix (Fin 3) (Fin νh) ℝ

/-- Compact spectrum parameter domain `𝒞_S = 𝒞_w × 𝒞_y`. -/
def paramSpaceS (νh : ℕ) (wMin wMax : Fin 3 → ℝ) : Set (SpectrumParam νh) :=
  paramSpaceW wMin wMax ×ˢ paramSpaceY νh

theorem paramSpaceS_def (νh : ℕ) (wMin wMax : Fin 3 → ℝ) :
    paramSpaceS νh wMin wMax = paramSpaceW wMin wMax ×ˢ paramSpaceY νh := by
  unfold paramSpaceS; rfl

@[simp]
theorem mem_paramSpaceS_iff (νh : ℕ) (wMin wMax : Fin 3 → ℝ) (S : SpectrumParam νh) :
    S ∈ paramSpaceS νh wMin wMax ↔ S.1 ∈ paramSpaceW wMin wMax ∧ S.2 ∈ paramSpaceY νh := by
  unfold paramSpaceS; rfl

/-- Deterministic spectral synthesis map `g^ν(x; S, z, φ)`. -/
def gaussianSynthesisMap {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (x : Space3) (S : SpectrumParam νh) (z φ : SpectralGrid νh → ℝ) : ℝ :=
  ∑ β : SpectralGrid νh,
    √(2 * perturbedSampleWeight χ q S.2 β) * z β *
      Real.cos (φ β + ∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j)

theorem gaussianSynthesisMap_def {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (x : Space3) (S : SpectrumParam νh) (z φ : SpectralGrid νh → ℝ) :
    gaussianSynthesisMap χ q x S z φ =
      ∑ β : SpectralGrid νh,
        √(2 * perturbedSampleWeight χ q S.2 β) * z β *
          Real.cos (φ β + ∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j) := by
  unfold gaussianSynthesisMap; rfl

/-- Cardinality `|ℬ| = (2 ν̂_s)³` of the full 3D spectral sampling grid. -/
theorem card_spectralGrid (νh : ℕ) : Fintype.card (SpectralGrid νh) = (2 * νh) ^ 3 := by
  simp [SpectralGrid]

/-- Cardinality `|ℬ̂| = ν̂_s³` of the positive-octant half-grid. -/
theorem card_halfSpectralGrid (νh : ℕ) : Fintype.card (HalfSpectralGrid νh) = νh ^ 3 := by
  simp [HalfSpectralGrid]

/-- Coordinate scaling relation `k_{j, β_j} = K_j τ_{β_j}` between physical and dimensionless
midpoint sampling nodes. -/
theorem spectralGridPoint_apply_eq_mul_unitGridCoord (K : Fin 3 → ℝ) {νh : ℕ}
    (β : SpectralGrid νh) (j : Fin 3) :
    spectralGridPoint K νh β j = K j * unitGridCoord νh (β j) := by
  have hb2 := (β 0).2
  have hνhR : (νh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [spectralGridPoint_apply, spectralStep_def, unitGridCoord_def]; field_simp

/-- Unbounded positive amplitude support `𝒞_z = {z ∈ ℝ^ℬ | ∀ β, z_β > 0}`. -/
def paramSpaceZ (νh : ℕ) : Set (SpectralGrid νh → ℝ) :=
  {z | ∀ β : SpectralGrid νh, 0 < z β}

theorem paramSpaceZ_def (νh : ℕ) :
    paramSpaceZ νh = {z | ∀ β : SpectralGrid νh, 0 < z β} := by
  unfold paramSpaceZ; rfl

@[simp]
theorem mem_paramSpaceZ_iff (νh : ℕ) (z : SpectralGrid νh → ℝ) :
    z ∈ paramSpaceZ νh ↔ ∀ β : SpectralGrid νh, 0 < z β := by
  unfold paramSpaceZ; rfl

/-- Compact phase support `𝒞_φ = {φ ∈ ℝ^ℬ | ∀ β, φ_β ∈ [0, 2π]}`. -/
def paramSpacePhi (νh : ℕ) : Set (SpectralGrid νh → ℝ) :=
  {φ | ∀ β : SpectralGrid νh, φ β ∈ Icc 0 (2 * Real.pi)}

theorem paramSpacePhi_def (νh : ℕ) :
    paramSpacePhi νh = {φ | ∀ β : SpectralGrid νh, φ β ∈ Icc 0 (2 * Real.pi)} := by
  unfold paramSpacePhi; rfl

@[simp]
theorem mem_paramSpacePhi_iff (νh : ℕ) (φ : SpectralGrid νh → ℝ) :
    φ ∈ paramSpacePhi νh ↔ ∀ β : SpectralGrid νh, φ β ∈ Icc 0 (2 * Real.pi) := by
  unfold paramSpacePhi; rfl

/-- Rayleigh amplitude map `z = √(-log ψ)` transforming `Uniform[0, 1]` variables to `𝒞_z`. -/
def rayleighAmplitude (ψ : ℝ) : ℝ :=
  √(-Real.log ψ)

theorem rayleighAmplitude_def (ψ : ℝ) : rayleighAmplitude ψ = √(-Real.log ψ) := by
  unfold rayleighAmplitude; rfl

@[simp]
theorem rayleighAmplitude_apply (ψ : ℝ) : rayleighAmplitude ψ = √(-Real.log ψ) := by
  unfold rayleighAmplitude; rfl

/-- Finite-dimensional stochastic-germ coordinate space `ℝ^{n_ξ}` (`n_ξ = 2 × 21 × ν`) storing the
21 amplitude vectors `(z^{mn})_{m ≤ n}` and 21 phase vectors `(φ^{mn})_{m ≤ n}`. -/
abbrev XiCoord (νh : ℕ) : Type :=
  (TauCeti.upperTriangle 6 → SpectralGrid νh → ℝ) ×
    (TauCeti.upperTriangle 6 → SpectralGrid νh → ℝ)

/-- Support subset `𝒞_ξ = (𝒞_z)^{21} × (𝒞_φ)^{21} ⊆ ℝ^{n_ξ}` of the random vector `Ξ`. -/
def paramSpaceXi (νh : ℕ) : Set (XiCoord νh) :=
  {ξ | (∀ mn : TauCeti.upperTriangle 6, ξ.1 mn ∈ paramSpaceZ νh) ∧
    (∀ mn : TauCeti.upperTriangle 6, ξ.2 mn ∈ paramSpacePhi νh)}

theorem paramSpaceXi_def (νh : ℕ) :
    paramSpaceXi νh =
      {ξ | (∀ mn : TauCeti.upperTriangle 6, ξ.1 mn ∈ paramSpaceZ νh) ∧
        (∀ mn : TauCeti.upperTriangle 6, ξ.2 mn ∈ paramSpacePhi νh)} := by
  unfold paramSpaceXi; rfl

@[simp]
theorem mem_paramSpaceXi_iff (νh : ℕ) (ξ : XiCoord νh) :
    ξ ∈ paramSpaceXi νh ↔
      (∀ mn : TauCeti.upperTriangle 6, ξ.1 mn ∈ paramSpaceZ νh) ∧
        (∀ mn : TauCeti.upperTriangle 6, ξ.2 mn ∈ paramSpacePhi νh) := by
  unfold paramSpaceXi; rfl

/-- Deterministic unit-mean `𝕄₆⁺`-valued matrix mapping `[c₀(x; S, ξ)]` constructed from the 21
spectral synthesis coordinates `g^ν(x; S, z^{mn}, φ^{mn})`. -/
def detUnitMatrixField {νh : ℕ} (δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (x : Space3) : Matrix (Fin 6) (Fin 6) ℝ :=
  gramMatrixField δc (fun mn ↦ gaussianSynthesisMap χ q x S (ξ.1 mn) (ξ.2 mn))

theorem detUnitMatrixField_def {νh : ℕ} (δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (x : Space3) :
    detUnitMatrixField δc χ q S ξ x =
      gramMatrixField δc (fun mn ↦ gaussianSynthesisMap χ q x S (ξ.1 mn) (ξ.2 mn)) := by
  unfold detUnitMatrixField; rfl

/-- Deterministic `𝕄₆⁺`-valued elasticity matrix mapping `[c(x; S, ξ)]` satisfying
`[ℂ(x; S)] = [c(x; S, Ξ)]`. -/
def detElasticityMatrix {νh : ℕ} (C₀ : PosDefMatrix6) (ε δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (x : Space3) : Matrix (Fin 6) (Fin 6) ℝ :=
  elasticityFieldMatrix C₀ ε (detUnitMatrixField δc χ q S ξ x)

theorem detElasticityMatrix_def {νh : ℕ} (C₀ : PosDefMatrix6) (ε δc : ℝ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ξ : XiCoord νh) (x : Space3) :
    detElasticityMatrix C₀ ε δc χ q S ξ x =
      elasticityFieldMatrix C₀ ε (detUnitMatrixField δc χ q S ξ x) := by
  unfold detElasticityMatrix; rfl

/-- Deterministic uniform Frobenius upper bound `γ_C(ξ)` on `[c₀(x; S, ξ)]`, independent of `x`
and `S`. -/
def detGammaBoundC {νh : ℕ} (δc : ℝ) (ξ : XiCoord νh) : ℝ :=
  sigmaC δc ^ 2 *
    (4 * ∑ m : Fin 6, alphaShape δc m +
      4 * ∑ m : Fin 6, ∑ β : SpectralGrid νh, (ξ.1 ⟨(m, m), le_rfl⟩ β) ^ 2 +
      2 * ∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
        ∑ β : SpectralGrid νh, (ξ.1 mn β) ^ 2)

theorem detGammaBoundC_def {νh : ℕ} (δc : ℝ) (ξ : XiCoord νh) :
    detGammaBoundC δc ξ =
      sigmaC δc ^ 2 *
        (4 * ∑ m : Fin 6, alphaShape δc m +
          4 * ∑ m : Fin 6, ∑ β : SpectralGrid νh, (ξ.1 ⟨(m, m), le_rfl⟩ β) ^ 2 +
          2 * ∑ mn ∈ Finset.univ.filter (fun ij : TauCeti.upperTriangle 6 ↦ ij.1.1 < ij.1.2),
            ∑ β : SpectralGrid νh, (ξ.1 mn β) ^ 2) := by
  unfold detGammaBoundC; rfl

/-- Deterministic uniform Frobenius upper bound `γ_ℂ(ξ) = c̲₁ (1 + ε)⁻¹ (ε √6 + γ_C(ξ))` on
`[c(x; S, ξ)]`, independent of `x` and `S`. -/
def detGammaBoundElasticity {νh : ℕ} (C₀ : PosDefMatrix6) (ε δc : ℝ) (ξ : XiCoord νh) : ℝ :=
  ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace * (1 + ε)⁻¹ * (ε * √6 + detGammaBoundC δc ξ)

theorem detGammaBoundElasticity_def {νh : ℕ} (C₀ : PosDefMatrix6) (ε δc : ℝ) (ξ : XiCoord νh) :
    detGammaBoundElasticity C₀ ε δc ξ =
      ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace * (1 + ε)⁻¹ * (ε * √6 + detGammaBoundC δc ξ) := by
  unfold detGammaBoundElasticity; rfl

/-- Uniform Rayleigh coercivity constant `c̲_ε = c̲₀ ε / (1 + ε)`. -/
def coercivityConst (c₀ ε : ℝ) : ℝ :=
  c₀ * ε / (1 + ε)

theorem coercivityConst_def (c₀ ε : ℝ) : coercivityConst c₀ ε = c₀ * ε / (1 + ε) := by
  unfold coercivityConst; rfl

@[simp]
theorem coercivityConst_apply (c₀ ε : ℝ) : coercivityConst c₀ ε = c₀ * ε / (1 + ε) := by
  unfold coercivityConst; rfl

end Papers.arxiv_2106_07706

end
