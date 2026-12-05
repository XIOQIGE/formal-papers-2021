module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, "Optimal explicit stabilized postprocessed
tau-leap method for the simulation of chemical kinetics", arXiv:2106.09339 (v1),
https://arxiv.org/abs/2106.09339. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_09339.ChemicalReaction
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Numerical experiment configurations and density distance area

Parameter configurations, stoichiometric conservation laws, equilibrium properties, and the
density distance area (`\mathrm{DDA}`) metric for the Section 5 numerical experiments
(`src/num_exp.tex`) of Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, *Optimal explicit
stabilized postprocessed $\tau$-leap method for the simulation of chemical kinetics*
(`arXiv:2106.09339v1`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_09339.expDamping`, `Papers.arxiv_2106_09339.rkcBeta_expDamping_eq`:
  default RKC damping parameter $\varepsilon = 0.05$ and stability factor $\beta(0.05) = 29/15$.
* `Papers.arxiv_2106_09339.densityDistanceArea`,
  `Papers.arxiv_2106_09339.densityDistanceArea_nonneg`,
  `Papers.arxiv_2106_09339.densityDistanceArea_self`,
  `Papers.arxiv_2106_09339.densityDistanceArea_comm`,
  `Papers.arxiv_2106_09339.densityDistanceArea_triangle`: the $L^1(\mathbb{R})$ density distance
  area $\mathrm{DDA}(\overline{p}, p) = \int_{\mathbb{R}} |\overline{p}(x) - p(x)| \, dx$ and its
  pseudometric properties.
* `Papers.arxiv_2106_09339.expSchloglRates`, `Papers.arxiv_2106_09339.expSchloglBuffered`,
  `Papers.arxiv_2106_09339.expSchloglParams`,
  `Papers.arxiv_2106_09339.expSchloglParams_props`: Section 5.1 Schlögl experiment.
* `Papers.arxiv_2106_09339.expMmRates`, `Papers.arxiv_2106_09339.expMmTransientTime`,
  `Papers.arxiv_2106_09339.expMmParams`,
  `Papers.arxiv_2106_09339.expMmParams_conservation`: Section 5.2 (``)
  Michaelis--Menten experiment.
* `Papers.arxiv_2106_09339.expNlRevRates`, `Papers.arxiv_2106_09339.expNlRevConserved`,
  `Papers.arxiv_2106_09339.expNlRevParams`,
  `Papers.arxiv_2106_09339.expNlRevParams_conservation_and_equilibrium`: Section 5.3
  (``) stiff nonlinear reversible reaction experiment.
* `Papers.arxiv_2106_09339.expGenFeedRates`, `Papers.arxiv_2106_09339.expGenFeedParams`,
  `Papers.arxiv_2106_09339.expGenFeedParams_conservation`: Section 5.4 (``)
  genetic positive feedback loop experiment.

## Source correspondence

* Section 5 (``): `expDamping`, `rkcBeta_expDamping_eq`.
* Section 5.1 (``): `expSchloglRates`, `expSchloglBuffered`, `expSchloglParams`,
  `expSchloglParams_props`, `densityDistanceArea`, `densityDistanceArea_nonneg`,
  `densityDistanceArea_self`, `densityDistanceArea_comm`, `densityDistanceArea_triangle`.
* Section 5.2 (``): `expMmRates`, `expMmTransientTime`, `expMmParams`,
  `expMmParams_conservation`.
* Section 5.3 (``, ``): `expNlRevRates`,
  `expNlRevConserved`, `expNlRevParams`, `expNlRevParams_conservation_and_equilibrium`.
* Section 5.4 (``, ``): `expGenFeedRates`, `expGenFeedParams`,
  `expGenFeedParams_conservation`.
-/

public section

open MeasureTheory NumericalAnalysis
open scoped BigOperators

namespace Papers.arxiv_2106_09339

/-! ### Default damping parameter and Density Distance Area (`DDA`) -/

/-- Default damping parameter `ε = 0.05` used in the PSK-τ-ROCK numerical experiments. -/
def expDamping : ℝ := 0.05

/-- Definitional unfolding of `Papers.arxiv_2106_09339.expDamping`. -/
theorem expDamping_def : expDamping = 0.05 := by rfl

/-- Rational form of the default damping parameter: `0.05 = 1 / 20`. -/
@[simp, grind =]
theorem expDamping_eq_rat : expDamping = 1 / 20 := by rw [expDamping_def]; norm_num

/-- Stability domain factor at default damping `ε = 0.05`: `β(0.05) = 116 / 60 = 29 / 15 > 0`. -/
theorem rkcBeta_expDamping_eq :
    rkcBeta expDamping = 116 / 60 ∧ rkcBeta expDamping = 29 / 15 ∧ 0 < rkcBeta expDamping := by
  rw [rkcBeta_def, expDamping_eq_rat]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Density Distance Area `DDA(pBar, p) = ∫ x, |pBar x - p x|` between an approximate density
`pBar` and a reference density `p` (`src/num_exp.tex`). -/
noncomputable def densityDistanceArea (pBar p : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, |pBar x - p x|

/-- Definitional unfolding of `Papers.arxiv_2106_09339.densityDistanceArea`. -/
theorem densityDistanceArea_def (pBar p : ℝ → ℝ) :
    densityDistanceArea pBar p = ∫ x : ℝ, |pBar x - p x| := by rfl

/-- The density distance area is always nonnegative. -/
theorem densityDistanceArea_nonneg (pBar p : ℝ → ℝ) : 0 ≤ densityDistanceArea pBar p := by
  rw [densityDistanceArea_def]
  exact integral_nonneg fun _ ↦ abs_nonneg _

/-- The density distance area from a density to itself vanishes. -/
@[simp]
theorem densityDistanceArea_self (p : ℝ → ℝ) : densityDistanceArea p p = 0 := by
  simp [densityDistanceArea_def]

/-- Symmetry of the density distance area: `DDA(pBar, p) = DDA(p, pBar)`. -/
theorem densityDistanceArea_comm (pBar p : ℝ → ℝ) :
    densityDistanceArea pBar p = densityDistanceArea p pBar := by
  simp only [densityDistanceArea_def, abs_sub_comm]

/-- Triangle inequality for the density distance area when consecutive differences have
integrable absolute deviations. -/
theorem densityDistanceArea_triangle {p₁ p₂ p₃ : ℝ → ℝ}
    (h₁₂ : Integrable (fun x ↦ |p₁ x - p₂ x|))
    (h₂₃ : Integrable (fun x ↦ |p₂ x - p₃ x|)) :
    densityDistanceArea p₁ p₃ ≤ densityDistanceArea p₁ p₂ + densityDistanceArea p₂ p₃ := by
  by_cases hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |p₁ x - p₃ x|) volume
  · have hint : Integrable (fun x : ℝ ↦ |p₁ x - p₃ x|) volume :=
      (h₁₂.add h₂₃).mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_sub_le (p₁ x) (p₂ x) (p₃ x))
    calc
      densityDistanceArea p₁ p₃
        = ∫ x : ℝ, |p₁ x - p₃ x| := densityDistanceArea_def p₁ p₃
      _ ≤ ∫ x : ℝ, (|p₁ x - p₂ x| + |p₂ x - p₃ x|) :=
          integral_mono hint (h₁₂.add h₂₃) fun x ↦ abs_sub_le (p₁ x) (p₂ x) (p₃ x)
      _ = densityDistanceArea p₁ p₂ + densityDistanceArea p₂ p₃ := by
          rw [integral_add h₁₂ h₂₃, densityDistanceArea_def, densityDistanceArea_def]
  · rw [densityDistanceArea_def, integral_undef fun h ↦ hmeas h.aestronglyMeasurable]
    exact add_nonneg (densityDistanceArea_nonneg p₁ p₂) (densityDistanceArea_nonneg p₂ p₃)

/-! ### Section 5.1: Nonstiff bistable Schlögl model (``) -/

/-- Reaction rate constants `(c₁, c₂, c₃, c₄)` for the Schlögl numerical experiment. -/
def expSchloglRates : Fin 4 → ℝ := ![3e-7, 1e-4, 1e-3, 3.5]

/-- Buffered molecule counts `(N₁, N₂)` for the Schlögl numerical experiment. -/
def expSchloglBuffered : Fin 2 → ℝ := ![10 ^ 5, 2 * 10 ^ 5]

/-- Numerical experiment configuration for the nonstiff bistable Schlögl model
(`src/num_exp.tex`, ``): `τ = 0.5`, `T = 50`, `X(0) = 250`, `ε = 0.05`. -/
noncomputable def expSchloglParams : TauLeapExperiment 1 4 :=
  ⟨schloglNetwork (expSchloglRates 0) (expSchloglRates 1) (expSchloglRates 2) (expSchloglRates 3)
    (expSchloglBuffered 0) (expSchloglBuffered 1), ![250], expDamping, 0.5, 50⟩

/-- Definitional unfolding of `Papers.arxiv_2106_09339.expSchloglParams`. -/
theorem expSchloglParams_def :
    expSchloglParams =
      ⟨schloglNetwork (expSchloglRates 0) (expSchloglRates 1) (expSchloglRates 2)
        (expSchloglRates 3) (expSchloglBuffered 0) (expSchloglBuffered 1),
        ![250], expDamping, 0.5, 50⟩ := by rfl

/-- Nonnegativity of initial rates and single-stage RKC stability bound for the Schlögl
experiment. -/
theorem expSchloglParams_props :
    (∀ j : Fin 4, 0 ≤ expSchloglParams.network.propensity j expSchloglParams.initialState *
      expSchloglParams.stepSize) ∧
      rkcBeta expSchloglParams.damping * (1 : ℝ) ^ 2 ≤
        rkcStabilityLimit 1 expSchloglParams.damping := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp [expSchloglParams_def, expSchloglRates, expSchloglBuffered] <;> norm_num
  · rw [expSchloglParams_def]; dsimp only
    have hε : 0 ≤ expDamping := by rw [expDamping_eq_rat]; norm_num
    simpa using rkcBeta_mul_sq_le_rkcStabilityLimit (le_refl 1) hε

/-! ### Section 5.2: Michaelis--Menten system (``) -/

/-- Reaction rate constants `(c₁, c₂, c₃)` for ``. -/
def expMmRates : Fin 3 → ℝ := ![1.66e-3, 1e-4, 1e3]

/-- Transient checkpoint time `T = 5` in ``. -/
def expMmTransientTime : ℝ := 5

/-- Numerical experiment configuration for ``: `τ = 0.25`, `T = 50`,
`X(0) = (3000, 120, 0, 0)ᵀ`, `ε = 0.05`. -/
def expMmParams : TauLeapExperiment 4 3 :=
  ⟨michaelisMentenNetwork (expMmRates 0) (expMmRates 1) (expMmRates 2),
    ![3000, 120, 0, 0], expDamping, 0.25, 50⟩

/-- Definitional unfolding of `Papers.arxiv_2106_09339.expMmParams`. -/
theorem expMmParams_def :
    expMmParams =
      ⟨michaelisMentenNetwork (expMmRates 0) (expMmRates 1) (expMmRates 2),
        ![3000, 120, 0, 0], expDamping, 0.25, 50⟩ := by rfl

/-- Enzyme (`120`) and substrate (`3000`) conservation for ``. -/
theorem expMmParams_conservation (τ : ℝ) (counts : Fin 3 → ℕ) :
    (expMmParams.network.tauLeapStep expMmParams.initialState τ counts 1 +
        expMmParams.network.tauLeapStep expMmParams.initialState τ counts 2 = 120) ∧
      (expMmParams.network.tauLeapStep expMmParams.initialState τ counts 0 +
        expMmParams.network.tauLeapStep expMmParams.initialState τ counts 2 +
        expMmParams.network.tauLeapStep expMmParams.initialState τ counts 3 = 3000) := by
  rw [expMmParams_def]; dsimp only
  rw [michaelisMentenNetwork_tauLeapStep_enzyme_conservation,
    michaelisMentenNetwork_tauLeapStep_substrate_conservation]; norm_num

/-! ### Section 5.3: Stiff nonlinear reversible reaction (``) -/

/-- Reaction rate constants `(c₁, c₂) = (50, 1000)` for ``. -/
def expNlRevRates : Fin 2 → ℝ := ![50, 1000]

/-- Conserved total monomer count `X_C = X₁ + 2 X₂ = 8380` in ``. -/
def expNlRevConserved : ℝ := 8380

/-- Numerical experiment configuration for ``: `τ = 0.01`, `T = 0.2`,
`X(0) = (400, 3990)ᵀ`, `ε = 0.05`. -/
noncomputable def expNlRevParams : TauLeapExperiment 2 2 :=
  ⟨nonlinearReversibleNetwork (expNlRevRates 0) (expNlRevRates 1),
    ![400, 3990], expDamping, 0.01, 0.2⟩

/-- Definitional unfolding of `Papers.arxiv_2106_09339.expNlRevParams`. -/
theorem expNlRevParams_def :
    expNlRevParams =
      ⟨nonlinearReversibleNetwork (expNlRevRates 0) (expNlRevRates 1),
        ![400, 3990], expDamping, 0.01, 0.2⟩ := by rfl

/-- Conservation of `X_C = 8380` and zero drift at `X(0)` in ``. -/
theorem expNlRevParams_conservation_and_equilibrium (τ : ℝ) (counts : Fin 2 → ℕ) :
    (expNlRevParams.initialState 0 + 2 * expNlRevParams.initialState 1 = expNlRevConserved) ∧
      (expNlRevParams.network.tauLeapStep expNlRevParams.initialState τ counts 0 +
        2 * expNlRevParams.network.tauLeapStep expNlRevParams.initialState τ counts 1 =
        expNlRevConserved) ∧
      (expNlRevParams.network.drift expNlRevParams.initialState = 0) := by
  rw [expNlRevParams_def]; dsimp only
  refine ⟨by rw [expNlRevConserved]; norm_num, ?_, ?_⟩
  · rw [nonlinearReversibleNetwork_tauLeapStep_conservation, expNlRevConserved]; norm_num
  · ext i
    fin_cases i <;>
      simp [ChemicalReactionNetwork.drift_apply, nonlinearReversibleNetwork_def,
        homodimerPropensity_def, expNlRevRates, Fin.sum_univ_two] <;> norm_num

/-! ### Section 5.4: Genetic positive feedback loop (``) -/

/-- Reaction rate constants `c = (50, 1000, 50, 1000, 1, 10, 3, 1, 6)` for ``. -/
def expGenFeedRates : Fin 9 → ℝ := ![50, 1000, 50, 1000, 1, 10, 3, 1, 6]

/-- Numerical experiment configuration for ``: `τ = 0.05`, `T = 100`,
`X(0) = (10, 0, 20, 0, 0)ᵀ`, `ε = 0.05`. -/
noncomputable def expGenFeedParams : TauLeapExperiment 5 9 :=
  ⟨geneticFeedbackNetwork expGenFeedRates, ![10, 0, 20, 0, 0], expDamping, 0.05, 100⟩

/-- Definitional unfolding of `Papers.arxiv_2106_09339.expGenFeedParams`. -/
theorem expGenFeedParams_def :
    expGenFeedParams =
      ⟨geneticFeedbackNetwork expGenFeedRates, ![10, 0, 20, 0, 0], expDamping, 0.05, 100⟩ := by rfl

/-- Total gene promoter count `X₃ + X₄ = 20` is conserved in ``. -/
theorem expGenFeedParams_conservation (τ : ℝ) (counts : Fin 9 → ℕ) :
    (expGenFeedParams.initialState 2 + expGenFeedParams.initialState 3 = 20) ∧
      (expGenFeedParams.network.tauLeapStep expGenFeedParams.initialState τ counts 2 +
        expGenFeedParams.network.tauLeapStep expGenFeedParams.initialState τ counts 3 = 20) := by
  rw [expGenFeedParams_def]; dsimp only
  refine ⟨by norm_num, ?_⟩
  rw [geneticFeedbackNetwork_tauLeapStep_conservation]; norm_num

end Papers.arxiv_2106_09339
