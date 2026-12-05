module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, "Optimal explicit stabilized postprocessed
tau-leap method for the simulation of chemical kinetics", arXiv:2106.09339 (v1),
https://arxiv.org/abs/2106.09339. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.ChebyshevStabilized
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Shared definitions for PSK-tau-ROCK chemical kinetics formalization

Core definitions, structures, stability polynomials, variance amplification factors, and stability
predicates shared across the modules of `Papers.arxiv_2106_09339` for Assyr Abdulle, Lia Gander,
and Giacomo Rosilho de Souza, *Optimal explicit stabilized postprocessed $\tau$-leap method for the
simulation of chemical kinetics* (`arXiv:2106.09339v1`).

## Main declarations

* `Papers.arxiv_2106_09339.ChemicalReactionNetwork`, `drift`, `compensatedNoise`, `tauLeapStep`,
  `poissonCountsMeasure`: well-stirred reaction network and explicit $\tau$-leap primitives.
* `Papers.arxiv_2106_09339.reversibleIsomerizationNetwork`, `reversibleIsomerizationLambda`,
  `reversibleIsomerizationDrift`, `stationaryProb`, `stationaryMeasure`, `stationaryMean`,
  `stationaryVariance`: the Section 4 reversible isomerization test equation and stationary law.
* `Papers.arxiv_2106_09339.skTauRockMu1`, `skTauRockNu1`, `skTauRockKappa1`, `pskAlpha`:
  Section 3 stage-1 SK-$\tau$-ROCK weights and PSK-$\tau$-ROCK postprocessor parameter.
* `Papers.arxiv_2106_09339.stabA`, `stabB`, `varianceAmpC`, `postVarianceAmpCBar`,
  `varianceAffineD`: Section 4 stability polynomials and variance amplification factors.
* `Papers.arxiv_2106_09339.IsAbsStableMeanAndVar`, `IsMeanSquareStable`: Definition 4.1.
* `Papers.arxiv_2106_09339.TauLeapExperiment`: Section 5 numerical experiment parameter record.
-/

public section

open Filter MeasureTheory NumericalAnalysis Polynomial Polynomial.Chebyshev ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2106_09339

/-! ### Chemical reaction networks and explicit tau-leap primitives -/

/-- A chemical reaction network with `N` species and `M` reactions, specified by propensity
functions `propensity j x` and stoichiometric state-change vectors `stoich j`. -/
@[ext]
structure ChemicalReactionNetwork (N M : ℕ) where
  /-- Propensity function `a_j(x)` of reaction `j` at state `x`. -/
  propensity : Fin M → (Fin N → ℝ) → ℝ
  /-- State-change (stoichiometric) vector `ν_j` of reaction `j`. -/
  stoich : Fin M → (Fin N → ℝ)

namespace ChemicalReactionNetwork

variable {N M : ℕ}

/-- The drift vector `f(x) = ∑_j a_j(x) • ν_j` of a chemical reaction network. -/
def drift (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) : Fin N → ℝ :=
  ∑ j : Fin M, net.propensity j x • net.stoich j

theorem drift_def (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) :
    net.drift x = ∑ j : Fin M, net.propensity j x • net.stoich j := by rfl

@[simp, grind =]
theorem drift_apply (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) (i : Fin N) :
    net.drift x i = ∑ j : Fin M, net.propensity j x * net.stoich j i := by simp [drift]

/-- The compensated discrete noise `Q(x, τ) = ∑_j (counts j - a_j(x) * τ) • ν_j` for reaction
counts `counts` over step size `τ`. -/
def compensatedNoise (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) (τ : ℝ)
    (counts : Fin M → ℕ) : Fin N → ℝ :=
  ∑ j : Fin M, ((counts j : ℝ) - net.propensity j x * τ) • net.stoich j

theorem compensatedNoise_def (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) (τ : ℝ)
    (counts : Fin M → ℕ) :
    net.compensatedNoise x τ counts =
      ∑ j : Fin M, ((counts j : ℝ) - net.propensity j x * τ) • net.stoich j := by rfl

@[simp, grind =]
theorem compensatedNoise_apply (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) (τ : ℝ)
    (counts : Fin M → ℕ) (i : Fin N) :
    net.compensatedNoise x τ counts i =
      ∑ j : Fin M, ((counts j : ℝ) - net.propensity j x * τ) * net.stoich j i := by
  simp [compensatedNoise]

/-- One step of the explicit tau-leap method: `x + ∑_j (counts j) • ν_j`. -/
def tauLeapStep (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) (_τ : ℝ)
    (counts : Fin M → ℕ) : Fin N → ℝ :=
  x + ∑ j : Fin M, (counts j : ℝ) • net.stoich j

theorem tauLeapStep_def (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) (τ : ℝ)
    (counts : Fin M → ℕ) :
    net.tauLeapStep x τ counts = x + ∑ j : Fin M, (counts j : ℝ) • net.stoich j := by rfl

@[simp, grind =]
theorem tauLeapStep_apply (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) (τ : ℝ)
    (counts : Fin M → ℕ) (i : Fin N) :
    net.tauLeapStep x τ counts i = x i + ∑ j : Fin M, (counts j : ℝ) * net.stoich j i := by
  simp [tauLeapStep]

/-- The independent Poisson product measure on reaction counts `Fin M → ℕ` for one tau-leap step
from state `x` with step size `τ`, where reaction `j` has rate `(a_j(x) * τ)₊`. -/
noncomputable def poissonCountsMeasure (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ)
    (τ : ℝ) : Measure (Fin M → ℕ) :=
  Measure.pi fun j ↦ ProbabilityTheory.poissonMeasure (Real.toNNReal (net.propensity j x * τ))

theorem poissonCountsMeasure_def (net : ChemicalReactionNetwork N M) (x : Fin N → ℝ) (τ : ℝ) :
    net.poissonCountsMeasure x τ =
      Measure.pi fun j ↦
        ProbabilityTheory.poissonMeasure (Real.toNNReal (net.propensity j x * τ)) := by rfl

/-- The Poisson product measure for one tau-leap step is a probability measure. -/
instance instIsProbabilityMeasurePoissonCountsMeasure (net : ChemicalReactionNetwork N M)
    (x : Fin N → ℝ) (τ : ℝ) : IsProbabilityMeasure (net.poissonCountsMeasure x τ) := by
  rw [poissonCountsMeasure]
  infer_instance

end ChemicalReactionNetwork

/-! ### Reversible isomerization test system and stationary law -/

/-- The reduced 1-species, 2-reaction reversible isomerization network `S₁ ⇌ S₂` with total
population `XT` and rate constants `c₁`, `c₂`. -/
def reversibleIsomerizationNetwork (c₁ c₂ XT : ℝ) : ChemicalReactionNetwork 1 2 where
  propensity := ![fun x ↦ c₁ * x 0, fun x ↦ c₂ * (XT - x 0)]
  stoich := ![fun _ ↦ -1, fun _ ↦ 1]

theorem reversibleIsomerizationNetwork_def (c₁ c₂ XT : ℝ) :
    reversibleIsomerizationNetwork c₁ c₂ XT =
      { propensity := ![fun x ↦ c₁ * x 0, fun x ↦ c₂ * (XT - x 0)]
        stoich := ![fun _ ↦ -1, fun _ ↦ 1] } := by rfl

@[simp, grind =]
theorem reversibleIsomerizationNetwork_propensity_zero (c₁ c₂ XT : ℝ) (x : Fin 1 → ℝ) :
    (reversibleIsomerizationNetwork c₁ c₂ XT).propensity 0 x = c₁ * x 0 := by rfl

@[simp, grind =]
theorem reversibleIsomerizationNetwork_propensity_one (c₁ c₂ XT : ℝ) (x : Fin 1 → ℝ) :
    (reversibleIsomerizationNetwork c₁ c₂ XT).propensity 1 x = c₂ * (XT - x 0) := by rfl

@[simp, grind =]
theorem reversibleIsomerizationNetwork_stoich_zero (c₁ c₂ XT : ℝ) (i : Fin 1) :
    (reversibleIsomerizationNetwork c₁ c₂ XT).stoich 0 i = -1 := by rfl

@[simp, grind =]
theorem reversibleIsomerizationNetwork_stoich_one (c₁ c₂ XT : ℝ) (i : Fin 1) :
    (reversibleIsomerizationNetwork c₁ c₂ XT).stoich 1 i = 1 := by rfl

/-- The stiffness eigenvalue `λ = -(c₁ + c₂)` of the reversible isomerization Jacobian. -/
def reversibleIsomerizationLambda (c₁ c₂ : ℝ) : ℝ := -(c₁ + c₂)

theorem reversibleIsomerizationLambda_def (c₁ c₂ : ℝ) :
    reversibleIsomerizationLambda c₁ c₂ = -(c₁ + c₂) := by rfl

/-- The scalar drift `f(x) = -(c₁ + c₂) * x + c₂ * XT` of the reversible isomerization system. -/
def reversibleIsomerizationDrift (c₁ c₂ XT x : ℝ) : ℝ := -(c₁ + c₂) * x + c₂ * XT

theorem reversibleIsomerizationDrift_def (c₁ c₂ XT x : ℝ) :
    reversibleIsomerizationDrift c₁ c₂ XT x = -(c₁ + c₂) * x + c₂ * XT := by rfl

/-- The stationary binomial success probability `p = c₂ / |λ| = c₂ / (c₁ + c₂)` in `[0, 1]`. -/
noncomputable def stationaryProb {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : 0 < c₁ + c₂) :
    unitInterval :=
  ⟨c₂ / |reversibleIsomerizationLambda c₁ c₂|, by
    have habs : |reversibleIsomerizationLambda c₁ c₂| = c₁ + c₂ := by
      rw [reversibleIsomerizationLambda, abs_neg, abs_of_pos hsum]
    rw [habs]
    exact ⟨div_nonneg hc₂ hsum.le, (div_le_one hsum).2 (by linarith)⟩⟩

@[simp, grind =]
theorem stationaryProb_val {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hsum : 0 < c₁ + c₂) :
    (stationaryProb hc₁ hc₂ hsum : ℝ) = c₂ / |reversibleIsomerizationLambda c₁ c₂| := by rfl

/-- The stationary probability measure of the reversible isomerization system on `ℝ`, given by the
real pushforward of the binomial law `Bin(XT, c₂ / |λ|)`. -/
noncomputable def stationaryMeasure (XT : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : 0 < c₁ + c₂) : Measure ℝ :=
  (ProbabilityTheory.binomial XT (stationaryProb hc₁ hc₂ hsum)).map (Nat.cast : ℕ → ℝ)

theorem stationaryMeasure_def (XT : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : 0 < c₁ + c₂) :
    stationaryMeasure XT hc₁ hc₂ hsum =
      (ProbabilityTheory.binomial XT (stationaryProb hc₁ hc₂ hsum)).map (Nat.cast : ℕ → ℝ) := by
  rfl

/-- The stationary measure of the reversible isomerization system is a probability measure. -/
instance instIsProbabilityMeasureStationaryMeasure (XT : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hsum : 0 < c₁ + c₂) :
    IsProbabilityMeasure (stationaryMeasure XT hc₁ hc₂ hsum) := by
  rw [stationaryMeasure, Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable]
  infer_instance

/-- The stationary mean `E[X_∞] = (c₂ / |λ|) * XT` of the reversible isomerization system. -/
noncomputable def stationaryMean (c₁ c₂ XT : ℝ) : ℝ :=
  c₂ / |reversibleIsomerizationLambda c₁ c₂| * XT

theorem stationaryMean_def (c₁ c₂ XT : ℝ) :
    stationaryMean c₁ c₂ XT = c₂ / |reversibleIsomerizationLambda c₁ c₂| * XT := by rfl

/-- The stationary variance `Var(X_∞) = (c₁ * c₂ / |λ|²) * XT` of the reversible isomerization
system. -/
noncomputable def stationaryVariance (c₁ c₂ XT : ℝ) : ℝ :=
  c₁ * c₂ / |reversibleIsomerizationLambda c₁ c₂| ^ 2 * XT

theorem stationaryVariance_def (c₁ c₂ XT : ℝ) :
    stationaryVariance c₁ c₂ XT = c₁ * c₂ / |reversibleIsomerizationLambda c₁ c₂| ^ 2 * XT := by rfl

/-! ### Stage-1 SK-tau-ROCK weights, stability polynomials, and amplification factors -/

/-- Stage-1 drift coefficient `μ₁(s, ε) = ω₁(s, ε) / ω₀(s, ε)` of SK-τ-ROCK. -/
noncomputable def skTauRockMu1 (s : ℕ) (ε : ℝ) : ℝ := rkcOmegaOne s ε / rkcOmegaZero s ε

theorem skTauRockMu1_def (s : ℕ) (ε : ℝ) :
    skTauRockMu1 s ε = rkcOmegaOne s ε / rkcOmegaZero s ε := by rfl

/-- Stage-1 inner-noise coefficient `ν₁(s, ε) = s ω₁(s, ε) / (2 ω₀(s, ε))` of SK-τ-ROCK. -/
noncomputable def skTauRockNu1 (s : ℕ) (ε : ℝ) : ℝ :=
  (s : ℝ) * rkcOmegaOne s ε / (2 * rkcOmegaZero s ε)

theorem skTauRockNu1_def (s : ℕ) (ε : ℝ) :
    skTauRockNu1 s ε = (s : ℝ) * rkcOmegaOne s ε / (2 * rkcOmegaZero s ε) := by rfl

/-- Stage-1 outer-noise coefficient `κ₁(s, ε) = s ω₁(s, ε) / ω₀(s, ε)` of SK-τ-ROCK. -/
noncomputable def skTauRockKappa1 (s : ℕ) (ε : ℝ) : ℝ :=
  (s : ℝ) * rkcOmegaOne s ε / rkcOmegaZero s ε

theorem skTauRockKappa1_def (s : ℕ) (ε : ℝ) :
    skTauRockKappa1 s ε = (s : ℝ) * rkcOmegaOne s ε / rkcOmegaZero s ε := by rfl

/-- Postprocessing parameter `α(s, ε) = √(ω₁(s, ε) / ω₀(s, ε)) / 2` of PSK-τ-ROCK. -/
noncomputable def pskAlpha (s : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (rkcOmegaOne s ε / rkcOmegaZero s ε) / 2

theorem pskAlpha_def (s : ℕ) (ε : ℝ) :
    pskAlpha s ε = Real.sqrt (rkcOmegaOne s ε / rkcOmegaZero s ε) / 2 := by rfl

/-- Damped stability polynomial `A_s(z) = T_s(ω₀ + ω₁ z) / T_s(ω₀)` of the SK-τ-ROCK step. -/
noncomputable def stabA (s : ℕ) (ε z : ℝ) : ℝ := rkcStabilityPoly s ε z

theorem stabA_def (s : ℕ) (ε z : ℝ) : stabA s ε z = rkcStabilityPoly s ε z := by rfl

/-- Noise-amplification stability polynomial
`B_s(z) = U_{s-1}(ω₀ + ω₁ z) / U_{s-1}(ω₀) * (1 + ω₁ / (2 ω₀) * z)` of the SK-τ-ROCK step. -/
noncomputable def stabB (s : ℕ) (ε z : ℝ) : ℝ :=
  (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) /
    (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε) *
    (1 + rkcOmegaOne s ε / (2 * rkcOmegaZero s ε) * z)

theorem stabB_def (s : ℕ) (ε z : ℝ) :
    stabB s ε z =
      (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) /
        (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε) *
        (1 + rkcOmegaOne s ε / (2 * rkcOmegaZero s ε) * z) := by rfl

/-- Un-postprocessed SK-τ-ROCK variance amplification factor
`c_s(z) = (-2 z B_s(z)²) / (1 - A_s(z)²)`. -/
noncomputable def varianceAmpC (s : ℕ) (ε z : ℝ) : ℝ :=
  (-2 * z * stabB s ε z ^ 2) / (1 - stabA s ε z ^ 2)

theorem varianceAmpC_def (s : ℕ) (ε z : ℝ) :
    varianceAmpC s ε z = (-2 * z * stabB s ε z ^ 2) / (1 - stabA s ε z ^ 2) := by rfl

/-- Postprocessed PSK-τ-ROCK variance amplification factor `c̄_s(z) = c_s(z) - 2 α² z`. -/
noncomputable def postVarianceAmpCBar (s : ℕ) (ε α z : ℝ) : ℝ :=
  varianceAmpC s ε z - 2 * α ^ 2 * z

theorem postVarianceAmpCBar_def (s : ℕ) (ε α z : ℝ) :
    postVarianceAmpCBar s ε α z = varianceAmpC s ε z - 2 * α ^ 2 * z := by rfl

/-- Affine endpoint interpolant `d_s(z) = 1 + (ω₁ / (2 ω₀)) z` passing through `(0, 1)` and
`(-ℓ_s^ε, 0)`. -/
noncomputable def varianceAffineD (s : ℕ) (ε z : ℝ) : ℝ :=
  1 + rkcOmegaOne s ε / (2 * rkcOmegaZero s ε) * z

theorem varianceAffineD_def (s : ℕ) (ε z : ℝ) :
    varianceAffineD s ε z = 1 + rkcOmegaOne s ε / (2 * rkcOmegaZero s ε) * z := by rfl

/-! ### Stability predicates (Definition 4.1) and Section 5 experiment record -/

/-- Definition 4.1 (`src/analysis.tex`, lines 26–29): `X` has absolutely stable mean and variance
iff `∫ X_n dP` and `Var(X_n)` remain bounded as `n → ∞`. -/
def IsAbsStableMeanAndVar {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    Prop :=
  (∃ C : ℝ, ∀ n, |∫ ω, X n ω ∂P| ≤ C) ∧ (∃ C : ℝ, ∀ n, ProbabilityTheory.variance (X n) P ≤ C)

theorem isAbsStableMeanAndVar_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) :
    IsAbsStableMeanAndVar X P ↔ (∃ C : ℝ, ∀ n, |∫ ω, X n ω ∂P| ≤ C) ∧
      (∃ C : ℝ, ∀ n, ProbabilityTheory.variance (X n) P ≤ C) := Iff.rfl

/-- Definition 4.1 (`src/analysis.tex`, lines 26–29): `X` is mean-square stable iff
`∫ X_n dP → 0` and `Var(X_n) → 0`. -/
def IsMeanSquareStable {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ProbabilityTheory.variance (X n) P) atTop (𝓝 0)

theorem isMeanSquareStable_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsMeanSquareStable X P ↔ Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ProbabilityTheory.variance (X n) P) atTop (𝓝 0) := Iff.rfl

/-- Parameter configuration for a numerical tau-leap simulation on a `ChemicalReactionNetwork`. -/
@[ext]
structure TauLeapExperiment (N M : ℕ) where
  /-- Reaction network with `N` species and `M` reactions. -/
  network : ChemicalReactionNetwork N M
  /-- Initial state vector `X(0)`. -/
  initialState : Fin N → ℝ
  /-- RKC damping parameter `ε`. -/
  damping : ℝ
  /-- Time step size `τ`. -/
  stepSize : ℝ
  /-- Final simulation time `T`. -/
  finalTime : ℝ

end Papers.arxiv_2106_09339
