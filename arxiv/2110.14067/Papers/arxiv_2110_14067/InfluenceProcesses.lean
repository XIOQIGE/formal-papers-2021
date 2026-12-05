module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14067.AutoregressiveRecognition
public import Papers.arxiv_2110_14067.SampleDeviation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Population Influence Processes and Stationary Gaussian AR(1) Benchmark

Defines the centered lagged product process `autocovCenteredLag`, the autocorrelation linearization
influence process `autocorrInfluence`, and the Yule–Walker AR($p$) linearization influence process
`arInfluence`, bridges each to `causalProcess (quadraticCombFunctional ...)`, characterizes unique
Yule–Walker AR($p$) coefficients via `(toeplitzCovMatrix p σ)⁻¹.mulVec (lagCovVec p σ)`, and
constructs a stationary causal Gaussian AR(1) benchmark (`ρ = 1 / 2`) witnessing short-range
dependence, weak stationarity, positive Toeplitz eigenvalues, block-scale exponent feasibility, and
uniform asymptotic $L^2$ partial-sum variance lower bounds across all three second-order inference
settings for `arXiv:2110.14067`.

## Main declarations

* `Papers.«arxiv-2110.14067».autocovCenteredLag`, `Papers.«arxiv-2110.14067».autocorrInfluence`,
  `Papers.«arxiv-2110.14067».arInfluence`: population centered/influence processes.
* `Papers.«arxiv-2110.14067».causalProcess_autocovSingleWeight_eq_autocovCenteredLag`,
  `Papers.«arxiv-2110.14067».causalProcess_autocorrLinWeight_eq_autocorrInfluence`,
  `Papers.«arxiv-2110.14067».causalProcess_arLinWeight_eq_arInfluence`: exact bridges from
  `quadraticCombFunctional` at canonical linearization weights.
* `Papers.«arxiv-2110.14067».isARCoeffs_iff_eq_inv_mulVec`,
  `Papers.«arxiv-2110.14067».isARCoeffs_iff_eq_inv_mulVec_of_eigenvalues_ge`: inverse-matrix
  characterizations of `IsARCoeffs`.
* `Papers.«arxiv-2110.14067».ar1BenchmarkFunctional`,
  `Papers.«arxiv-2110.14067».isShortRangeDependentScalar_ar1BenchmarkFunctional`,
  `Papers.«arxiv-2110.14067».isWeaklyStationary_ar1Benchmark`,
  `Papers.«arxiv-2110.14067».autocovariance_ar1Benchmark`,
  `Papers.«arxiv-2110.14067».isARCoeffs_ar1Benchmark`,
  `Papers.«arxiv-2110.14067».eigenvalues_toeplitzCovMatrix_ar1Benchmark`,
  `Papers.«arxiv-2110.14067».gaussianApproxExponentCond_ar1Benchmark`,
  `Papers.«arxiv-2110.14067».eventually_var_autocovCenteredLag_ar1Benchmark`,
  `Papers.«arxiv-2110.14067».eventually_var_autocorrInfluence_ar1Benchmark`,
  `Papers.«arxiv-2110.14067».eventually_var_arInfluence_ar1Benchmark`: intended-domain stationary
  Gaussian AR(1) benchmark and asymptotic partial-sum $L^2$ non-degeneracy bounds.

## Source correspondence

Corresponds to `Arxiv.tex` (`arXiv:2110.14067`):
* `\eqref{eq.minVARAUTO}` (`Arxiv.tex:475`), `\eqref{eq.minVARCOEF}` (`Arxiv.tex:493-497`),
  `\eqref{eq.def_ARcoef}`–`\eqref{eq.cond_AUTOCORR}` (`Arxiv.tex:678-691`), and quadratic-weight
  identities (`Arxiv.tex:1603-1609`, `1647-1648`, `1708-1716`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### Section 1: Population Influence Processes and Quadratic-Functional Bridges -/

section InfluenceProcesses

/-- Centered lagged product process $X_i X_{i - j} - \sigma_j$ for sample autocovariance
linearization. -/
noncomputable def autocovCenteredLag {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ)
    (P : Measure Ω) (i : ℤ) (j : ℕ) (ω : Ω) : ℝ :=
  X i ω * X (i - (j : ℤ)) ω - autocovariance X P (j : ℤ)
lemma autocovCenteredLag_def {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (i : ℤ) (j : ℕ) :
    autocovCenteredLag X P i j =
      fun ω ↦ X i ω * X (i - (j : ℤ)) ω - autocovariance X P (j : ℤ) := by rfl
@[simp, grind =] lemma autocovCenteredLag_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ)
    (P : Measure Ω) (i : ℤ) (j : ℕ) (ω : Ω) :
    autocovCenteredLag X P i j ω =
      X i ω * X (i - (j : ℤ)) ω - autocovariance X P (j : ℤ) := by rfl

/-- Population autocorrelation linearization influence process
$Z_{i, j} = -(\sigma_j / \sigma_0^2)(X_i^2 - \sigma_0) + \sigma_0^{-1}(X_i X_{i - j} - \sigma_j)$.
-/
noncomputable def autocorrInfluence {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ)
    (P : Measure Ω) (i : ℤ) (j : ℕ) (ω : Ω) : ℝ :=
  -(autocovariance X P (j : ℤ) / (autocovariance X P 0) ^ 2) *
      ((X i ω) ^ 2 - autocovariance X P 0) +
    (1 / autocovariance X P 0) * (X i ω * X (i - (j : ℤ)) ω - autocovariance X P (j : ℤ))
lemma autocorrInfluence_def {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (i : ℤ) (j : ℕ) :
    autocorrInfluence X P i j = fun ω ↦
      -(autocovariance X P (j : ℤ) / (autocovariance X P 0) ^ 2) *
          ((X i ω) ^ 2 - autocovariance X P 0) +
        (1 / autocovariance X P 0) *
          (X i ω * X (i - (j : ℤ)) ω - autocovariance X P (j : ℤ)) := by rfl
@[simp, grind =] lemma autocorrInfluence_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ)
    (P : Measure Ω) (i : ℤ) (j : ℕ) (ω : Ω) :
    autocorrInfluence X P i j ω =
      -(autocovariance X P (j : ℤ) / (autocovariance X P 0) ^ 2) *
          ((X i ω) ^ 2 - autocovariance X P 0) +
        (1 / autocovariance X P 0) *
          (X i ω * X (i - (j : ℤ)) ω - autocovariance X P (j : ℤ)) := by rfl

/-- Population Yule–Walker AR($p$) linearization influence process
$Z_{i, j} = \sum_{k = 0}^p b_{j k} (X_i X_{i - k} - \sigma_k)$. -/
noncomputable def arInfluence {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (p : ℕ) (i : ℤ) (j : Fin p) (ω : Ω) : ℝ :=
  ∑ k : Fin (p + 1),
    arLinearizationCol p (toeplitzCovMatrix p (fun l ↦ autocovariance X P (l : ℤ)))⁻¹
      (lagCovVec p (fun l ↦ autocovariance X P (l : ℤ))) k j *
      (X i ω * X (i - (k.1 : ℤ)) ω - autocovariance X P (k.1 : ℤ))
lemma arInfluence_def {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ) (P : Measure Ω)
    (p : ℕ) (i : ℤ) (j : Fin p) :
    arInfluence X P p i j = fun ω ↦ ∑ k : Fin (p + 1),
      arLinearizationCol p (toeplitzCovMatrix p (fun l ↦ autocovariance X P (l : ℤ)))⁻¹
        (lagCovVec p (fun l ↦ autocovariance X P (l : ℤ))) k j *
        (X i ω * X (i - (k.1 : ℤ)) ω - autocovariance X P (k.1 : ℤ)) := by rfl
@[simp, grind =] lemma arInfluence_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℤ → Ω → ℝ)
    (P : Measure Ω) (p : ℕ) (i : ℤ) (j : Fin p) (ω : Ω) :
    arInfluence X P p i j ω = ∑ k : Fin (p + 1),
      arLinearizationCol p (toeplitzCovMatrix p (fun l ↦ autocovariance X P (l : ℤ)))⁻¹
        (lagCovVec p (fun l ↦ autocovariance X P (l : ℤ))) k j *
        (X i ω * X (i - (k.1 : ℤ)) ω - autocovariance X P (k.1 : ℤ)) := by rfl

/-- Bridge from `quadraticCombFunctional` at `autocovSingleWeight d j` (`j ≤ d`) to
`autocovCenteredLag` for a mean-zero weakly stationary causal process. -/
theorem causalProcess_autocovSingleWeight_eq_autocovCenteredLag
    {E : Type*} [MeasurableSpace E] {g : ℤ → (ℕ → E) → ℝ} {μ : ℤ → Measure E} {d j : ℕ}
    (hj : j ≤ d)
    (hstat : IsWeaklyStationary (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ))
    (hmean : ∫ ω, causalProcess (g 0) 0 ω ∂Measure.infinitePi μ = 0) (i : ℤ) (ω : ℤ → E) :
    causalProcess (quadraticCombFunctional g μ d (autocovSingleWeight d j) i) i ω =
      autocovCenteredLag (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) i j ω :=
  causalProcess_quadraticCombFunctional_autocovSingleWeight hj hstat hmean i ω

/-- Bridge from `quadraticCombFunctional` at `autocorrLinWeight` (`j ≤ d`) to `autocorrInfluence`
for a mean-zero weakly stationary causal process. -/
theorem causalProcess_autocorrLinWeight_eq_autocorrInfluence
    {E : Type*} [MeasurableSpace E] {g : ℤ → (ℕ → E) → ℝ} {μ : ℤ → Measure E} {d j : ℕ}
    (hj : j ≤ d)
    (hstat : IsWeaklyStationary (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ))
    (hmean : ∫ ω, causalProcess (g 0) 0 ω ∂Measure.infinitePi μ = 0) (i : ℤ) (ω : ℤ → E) :
    causalProcess (quadraticCombFunctional g μ d (autocorrLinWeight d
        (fun l ↦ autocovariance (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) (l : ℤ))
        j) i) i ω =
      autocorrInfluence (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) i j ω := by
  simpa [autocorrInfluence_apply] using causalProcess_quadraticCombFunctional_autocorrLinWeight hj
    (fun l ↦ autocovariance (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) (l : ℤ))
    hstat hmean i ω

/-- Bridge from `quadraticCombFunctional` at `arLinWeight` to `arInfluence` for a mean-zero weakly
stationary causal process. -/
theorem causalProcess_arLinWeight_eq_arInfluence
    {E : Type*} [MeasurableSpace E] {g : ℤ → (ℕ → E) → ℝ} {μ : ℤ → Measure E}
    (p : ℕ) (j : Fin p)
    (hstat : IsWeaklyStationary (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ))
    (hmean : ∫ ω, causalProcess (g 0) 0 ω ∂Measure.infinitePi μ = 0) (i : ℤ) (ω : ℤ → E) :
    causalProcess (quadraticCombFunctional g μ p (arLinWeight p
        (fun l ↦ autocovariance (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) (l : ℤ))
        j) i) i ω =
      arInfluence (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) p i j ω :=
  causalProcess_quadraticCombFunctional_arLinWeight p
    (fun l ↦ autocovariance (fun r ↦ causalProcess (g r) r) (Measure.infinitePi μ) (l : ℤ))
    j hstat hmean i ω

/-- Under invertibility of `toeplitzCovMatrix p σ`, `IsARCoeffs p σ a` holds if and only if
`a = (toeplitzCovMatrix p σ)⁻¹.mulVec (lagCovVec p σ)`. -/
theorem isARCoeffs_iff_eq_inv_mulVec {p : ℕ} {σ : ℕ → ℝ} {a : Fin p → ℝ}
    (hS : IsUnit (toeplitzCovMatrix p σ)) :
    IsARCoeffs p σ a ↔ a = (toeplitzCovMatrix p σ)⁻¹.mulVec (lagCovVec p σ) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hS; rw [isARCoeffs_iff_mulVec]; constructor
  · intro h
    calc a = ((toeplitzCovMatrix p σ)⁻¹ * toeplitzCovMatrix p σ).mulVec a := by
            rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (toeplitzCovMatrix p σ)⁻¹.mulVec (lagCovVec p σ) := by rw [← Matrix.mulVec_mulVec, h]
  · rintro rfl; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Under a strict positive lower bound `0 < c` on all eigenvalues of `toeplitzCovMatrix p σ`,
`IsARCoeffs p σ a` holds if and only if `a = (toeplitzCovMatrix p σ)⁻¹.mulVec (lagCovVec p σ)`. -/
theorem isARCoeffs_iff_eq_inv_mulVec_of_eigenvalues_ge {p : ℕ} {σ : ℕ → ℝ} {a : Fin p → ℝ}
    {c : ℝ} (hc : 0 < c)
    (heig : ∀ i : Fin p, c ≤ (isHermitian_toeplitzCovMatrix p σ).eigenvalues i) :
    IsARCoeffs p σ a ↔ a = (toeplitzCovMatrix p σ)⁻¹.mulVec (lagCovVec p σ) :=
  isARCoeffs_iff_eq_inv_mulVec
    (posDef_isUnit_opNorm_inv_le_of_coercive (isHermitian_toeplitzCovMatrix p σ) hc
      (inner_toEuclideanCLM_ge_of_eigenvalues_ge (isHermitian_toeplitzCovMatrix p σ) heig)).2.1
end InfluenceProcesses

/-! ### Section 2: Stationary Causal Gaussian AR(1) Benchmark (`ρ = 1 / 2`) -/
section AR1Benchmark
private noncomputable abbrev stdGaussProd : Measure (ℤ → ℝ) :=
  Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1

/-- Causal linear filter functional generating the stationary Gaussian AR(1) benchmark
$X_i = \sum_{j = 0}^\infty 2^{-j} e_{i - j}$. -/
noncomputable def ar1BenchmarkFunctional (i : ℤ) (u : ℕ → ℝ) : ℝ :=
  causalLinearFunctional (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) (fun _ v ↦ v 0) i u
lemma ar1BenchmarkFunctional_def (i : ℤ) :
    ar1BenchmarkFunctional i =
      causalLinearFunctional (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) (fun _ v ↦ v 0) i := by rfl
@[simp, grind =] lemma ar1BenchmarkFunctional_apply (i : ℤ) (u : ℕ → ℝ) :
    ar1BenchmarkFunctional i u =
      causalLinearFunctional (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) (fun _ v ↦ v 0) i u := by rfl
private noncomputable abbrev ar1BenchmarkProcess (i : ℤ) (ω : ℤ → ℝ) : ℝ :=
  causalProcess (ar1BenchmarkFunctional i) i ω

private lemma memLp_eval_stdGauss (i : ℤ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω : ℤ → ℝ ↦ ω i) p stdGaussProd :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1) i)
private lemma integral_comp_eval_stdGauss {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 1)) (i : ℤ) :
    ∫ ω, f (ω i) ∂stdGaussProd = ∫ x, f x ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1) i
  have hm := integral_map (μ := stdGaussProd) (φ := fun ω : ℤ → ℝ ↦ ω i)
    (measurable_pi_apply i).aemeasurable (f := f) (by rwa [hmp.map_eq])
  rwa [hmp.map_eq, eq_comm] at hm
private lemma integral_eval_stdGauss (i : ℤ) : ∫ ω, ω i ∂stdGaussProd = 0 :=
  (integral_comp_eval_stdGauss measurable_id.aestronglyMeasurable i).trans integral_id_gaussianReal
private lemma integral_sq_eval_stdGauss (i : ℤ) : ∫ ω, (ω i) ^ 2 ∂stdGaussProd = 1 := by
  simpa using (integral_comp_eval_stdGauss (f := fun x : ℝ ↦ x ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable i).trans
    (TauCeti.Probability.integral_sq_gaussianReal 0 1)
private lemma integral_pow_four_eval_stdGauss (i : ℤ) : ∫ ω, (ω i) ^ 4 ∂stdGaussProd = 3 := by
  simpa [integral_comp_eval_stdGauss (f := fun x : ℝ ↦ x ^ 4)
    (measurable_id.pow_const 4).aestronglyMeasurable i] using
    TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
private lemma isShortRangeDependentScalar_stdGaussian_20_5_2 :
    IsShortRangeDependentScalar (fun _ _ ↦ gaussianReal 0 1) (fun _ _ u ↦ u 0) 20 (5 / 2) := by
  have hm1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 20 := by norm_num
  have heLp_eq (i : ℤ) : eLpNorm (causalProcess (fun u : ℕ → ℝ ↦ u 0) i) (ENNReal.ofReal 20)
      stdGaussProd = eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal 20) (gaussianReal 0 1) := by
    rw [show causalProcess (fun u : ℕ → ℝ ↦ u 0) i = id ∘ Function.eval i by ext ω; simp]
    exact eLpNorm_comp_measurePreserving (aestronglyMeasurable_id (μ := gaussianReal 0 1))
      (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1) i) (p := ENNReal.ofReal 20)
  have hmem_i (i : ℤ) :
      MemLp (causalProcess (fun u : ℕ → ℝ ↦ u 0) i) (ENNReal.ofReal 20) stdGaussProd := by
    simpa only [causalProcess_def, Nat.cast_zero, sub_zero] using
      memLp_eval_stdGauss i (ENNReal.ofReal 20) ENNReal.ofReal_ne_top
  set C0 : ℝ := (eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal 20) (gaussianReal 0 1)).toReal
  rw [isShortRangeDependentScalar_iff, isMediumRangeDependent_iff]
  refine ⟨by norm_num, by norm_num, le_rfl, fun _ _ _ ↦ measurable_pi_apply 0, fun _ i _ ↦ hmem_i i,
    fun _ i _ ↦ by simpa [causalProcess_apply] using integral_eval_stdGauss i,
    fun _ ↦ ⟨C0, ENNReal.toReal_nonneg, fun i _ ↦ le_of_eq (congrArg ENNReal.toReal (heLp_eq i))⟩,
    ⟨C0, ENNReal.toReal_nonneg, Eventually.of_forall fun _ i _ ↦
      le_of_eq (congrArg ENNReal.toReal (heLp_eq i))⟩,
    ⟨2 * C0, by positivity, Eventually.of_forall fun _ ↦ ⟨fun l ↦
      bddAbove_range_physDepCoeff_of_eLpNorm_le hm1 (fun _ _ ↦ measurable_pi_apply 0) (C := C0)
        (fun i _ ↦ ⟨hmem_i i, le_of_eq (congrArg ENNReal.toReal (heLp_eq i))⟩) (l : ℤ),
      fun k ↦ ?_⟩⟩⟩
  have hzero_pos {l : ℕ} (hl : 0 < l) : supPhysDepCoeff (fun _ (_ : Unit) (u : ℕ → ℝ) ↦ u 0)
      (fun _ ↦ gaussianReal 0 1) (ENNReal.ofReal 20) (l : ℤ) = 0 := by
    rw [supPhysDepCoeff_def]
    refine le_antisymm (csSup_le ⟨_, ⟨(0, ()), rfl⟩⟩ fun _ ⟨⟨i, _⟩, h⟩ ↦ h ▸ le_of_eq ?_)
      (Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ h ▸ physDepCoeff_nonneg _ _ _ _ _)
    change physDepCoeff (fun u : ℕ → ℝ ↦ u 0) (fun _ ↦ gaussianReal 0 1) (ENNReal.ofReal 20) i l = 0
    rw [physDepCoeff_def, show (fun w : (ℤ → ℝ) × (ℤ → ℝ) ↦
        causalProcess (fun u : ℕ → ℝ ↦ u 0) i w.1 -
          coupledCausalProcess (fun u : ℕ → ℝ ↦ u 0) i (l : ℤ) w) = 0 by
      ext w; simp [Function.update_of_ne (by omega : i ≠ i - (l : ℤ))],
      eLpNorm_zero, ENNReal.toReal_zero]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun l hl ↦ hzero_pos (by
      simp only [Finset.mem_singleton] at hl; omega), ?_⟩
  rw [Real.rpow_zero, mul_one, tsum_eq_single 0 fun l hl ↦ hzero_pos (by omega), add_zero]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Real.one_rpow, one_mul, supPhysDepCoeff_def]
    refine csSup_le ⟨_, ⟨(0, ()), rfl⟩⟩ fun _ ⟨⟨i, _⟩, h⟩ ↦ h ▸ ?_
    exact (physDepCoeff_le_two_mul_eLpNorm (measurable_pi_apply 0) hm1 (hmem_i i) 0).trans_eq
      (congrArg (fun x ↦ 2 * ENNReal.toReal x) (heLp_eq i))
  | succ k => rw [hzero_pos (Nat.succ_pos k), mul_zero]; positivity
private lemma summable_abs_half_pow : Summable (fun j : ℕ ↦ |(1 / 2 : ℝ) ^ j|) := by
  simpa only [abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
private lemma ar1BenchmarkProcess_eq_causalLinearProcess :
    (fun i ↦ causalProcess (ar1BenchmarkFunctional i) i) =
      causalLinearProcess (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) example1LinearNoise := by
  ext i ω; rw [ar1BenchmarkFunctional_def, causalProcess_causalLinearFunctional,
    show (fun t ↦ causalProcess (fun v : ℕ → ℝ ↦ v 0) t) = example1LinearNoise by ext t x; simp]

/-- The Gaussian AR(1) benchmark functional is $(20, 5 / 2)$-short range dependent. -/
theorem isShortRangeDependentScalar_ar1BenchmarkFunctional :
    IsShortRangeDependentScalar (fun _ _ ↦ gaussianReal 0 1)
      (fun _ ↦ ar1BenchmarkFunctional) 20 (5 / 2) :=
  isShortRangeDependentScalar_causalLinearFunctional isShortRangeDependentScalar_stdGaussian_20_5_2
    (fun _ j ↦ (1 / 2 : ℝ) ^ j) (fun _ ↦ summable_abs_half_pow)
    ⟨1, zero_le_one, 2, one_lt_two, Eventually.of_forall fun _ j ↦ by
      rw [one_mul, zpow_neg, zpow_natCast, ← inv_pow, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div]⟩

/-- Weak stationarity of the Gaussian AR(1) benchmark process on `stdGaussProd`. -/
theorem isWeaklyStationary_ar1Benchmark :
    IsWeaklyStationary (fun i ↦ causalProcess (ar1BenchmarkFunctional i) i)
      (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) := by
  rw [ar1BenchmarkProcess_eq_causalLinearProcess]
  exact isWeaklyStationary_causalLinearProcess isWhiteNoise_example1LinearNoise.isWeaklyStationary
    summable_abs_half_pow

private lemma integral_ar1Benchmark_eq_zero (i : ℤ) :
    ∫ ω, ar1BenchmarkProcess i ω ∂stdGaussProd = 0 := by
  change ∫ ω, (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r) i ω ∂stdGaussProd = 0
  rw [ar1BenchmarkProcess_eq_causalLinearProcess]
  exact integral_ar1_eq_zero isWhiteNoise_example1LinearNoise (by norm_num) i

/-- Exact geometric autocovariance $\sigma_k = (4 / 3) (1 / 2)^k$ of the Gaussian AR(1) benchmark
process. -/
theorem autocovariance_ar1Benchmark (k : ℕ) :
    autocovariance (fun i ↦ causalProcess (ar1BenchmarkFunctional i) i)
      (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) (k : ℤ) =
      (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ k := by
  rw [← autocovariance_eq_integral_mul_of_integral_zero isWeaklyStationary_ar1Benchmark
    (integral_ar1Benchmark_eq_zero 0) (k : ℤ) (k : ℤ), sub_self,
    congrFun ar1BenchmarkProcess_eq_causalLinearProcess (k : ℤ),
    congrFun ar1BenchmarkProcess_eq_causalLinearProcess 0,
    integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)]
  have hmul := integral_ar1_mul_eq isWhiteNoise_example1LinearNoise
    (by norm_num : |(1 / 2 : ℝ)| < 1) 0 k
  rw [zero_add] at hmul; rw [hmul]; ring

/-- The Gaussian AR(1) benchmark autocovariance sequence satisfies the order-1 Yule–Walker equation
with parameter $a_1 = 1 / 2$. -/
theorem isARCoeffs_ar1Benchmark :
    IsARCoeffs 1 (fun k ↦ autocovariance (fun i ↦ causalProcess (ar1BenchmarkFunctional i) i)
      (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) (k : ℤ)) (fun _ ↦ 1 / 2) := by
  rw [isARCoeffs_iff]; intro k; fin_cases k
  simp only [Fin.val_zero, zero_add, Fin.sum_univ_one, Nat.cast_zero, sub_self, Int.natAbs_zero,
    Nat.cast_one]
  have h0 := autocovariance_ar1Benchmark 0; have h1 := autocovariance_ar1Benchmark 1
  simp only [Nat.cast_zero, Nat.cast_one] at h0 h1; rw [h0, h1]; norm_num

/-- Every eigenvalue of the $1 \times 1$ Toeplitz covariance matrix of the Gaussian AR(1) benchmark
is bounded below by $1$. -/
theorem eigenvalues_toeplitzCovMatrix_ar1Benchmark :
    ∀ i : Fin 1, (1 : ℝ) ≤ (isHermitian_toeplitzCovMatrix 1
      (fun k ↦ autocovariance (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r)
        (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) (k : ℤ))).eigenvalues i := by
  intro i
  set σ : ℕ → ℝ := fun k ↦ autocovariance (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r)
    (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) (k : ℤ)
  have hσ0 : σ 0 = 4 / 3 := by dsimp only [σ]; rw [autocovariance_ar1Benchmark]; norm_num
  have hnorm : ‖(isHermitian_toeplitzCovMatrix 1 σ).eigenvectorBasis i‖ = 1 :=
    (isHermitian_toeplitzCovMatrix 1 σ).eigenvectorBasis.orthonormal.1 i
  have hb0 : ((isHermitian_toeplitzCovMatrix 1 σ).eigenvectorBasis i).ofLp 0 ≠ 0 := fun h0 ↦ by
    have hzero : (isHermitian_toeplitzCovMatrix 1 σ).eigenvectorBasis i = 0 :=
      WithLp.ofLp_injective 2 (funext fun j ↦ by fin_cases j; exact h0)
    rw [hzero, norm_zero] at hnorm; norm_num at hnorm
  have heig := congrFun ((isHermitian_toeplitzCovMatrix 1 σ).mulVec_eigenvectorBasis i) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, toeplitzCovMatrix_apply, Fin.val_zero,
    Nat.cast_zero, sub_self, Int.natAbs_zero, Pi.smul_apply, smul_eq_mul, hσ0] at heig
  linarith [mul_right_cancel₀ hb0 heig.symm]

/-- Concrete block-scale exponent feasibility witness for the $(20, 5 / 2)$ Gaussian AR(1)
benchmark with $\mathcal{B} = \alpha_p = 1 / 80$, $\alpha_s = 1 / 6$, and $\alpha_l = 1 / 2$. -/
theorem gaussianApproxExponentCond_ar1Benchmark :
    GaussianApproxExponentCond 20 (5 / 2) (1 / 80) (1 / 80) (1 / 6) (1 / 2) := by
  rw [gaussianApproxExponentCond_iff]; norm_num

/-! ### Section 3: Asymptotic $L^2$ Partial-Sum Variance Lower Bounds -/

private lemma autocovariance_ar1Benchmark_zero :
    autocovariance (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r) stdGaussProd 0 = 4 / 3 := by
  have h := autocovariance_ar1Benchmark 0; norm_num at h; exact h
private lemma autocovariance_ar1Benchmark_one :
    autocovariance (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r) stdGaussProd 1 = 2 / 3 := by
  have h := autocovariance_ar1Benchmark 1; norm_num at h; exact h
private lemma meas_coord_stdGauss {S : Set ℤ} {r : ℤ} (hr : r ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (fun k (x : ℤ → ℝ) ↦ x k) S] (fun ω ↦ ω r) :=
  TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun k (x : ℤ → ℝ) ↦ x k) hr
private lemma integral_comp_eval_mul_block (i : ℤ) {g : ℝ → ℝ} {f : (ℤ → ℝ) → ℝ}
    (hg : Measurable g)
    (hf : Measurable[TauCeti.Probability.blockSigma (fun r (x : ℤ → ℝ) ↦ x r) (Set.Iio i)] f) :
    ∫ ω, g (ω i) * f ω ∂stdGaussProd =
      (∫ ω, g (ω i) ∂stdGaussProd) * ∫ ω, f ω ∂stdGaussProd := by
  have hind : IndepFun (fun ω : ℤ → ℝ ↦ g (ω i)) f stdGaussProd :=
    (TauCeti.Probability.indepFun_of_measurable_blockSigma
      ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ gaussianReal 0 1)).precomp
        Subtype.val_injective)
      (fun r _ ↦ measurable_pi_apply r) (Set.disjoint_singleton_left.mpr (by simp))
      (meas_coord_stdGauss (S := {i}) rfl) hf).comp hg measurable_id
  exact hind.integral_fun_mul_eq_mul_integral (hg.comp (measurable_pi_apply i)).aestronglyMeasurable
    (hf.mono (TauCeti.Probability.blockSigma_le _ fun r _ ↦ measurable_pi_apply r)
      le_rfl).aestronglyMeasurable
private lemma measurable_blockSigma_ar1BenchmarkProcess {S : Set ℤ} {k : ℤ}
    (hk : ∀ j : ℕ, k - (j : ℤ) ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (fun r (x : ℤ → ℝ) ↦ x r) S]
      (ar1BenchmarkProcess k) := by
  let mS : MeasurableSpace (ℤ → ℝ) :=
    TauCeti.Probability.blockSigma (fun r (x : ℤ → ℝ) ↦ x r) S
  have heq : ar1BenchmarkProcess k =
      fun ω : ℤ → ℝ ↦ ∑' j : ℕ, (1 / 2 : ℝ) ^ j * ω (k - (j : ℤ)) := by
    ext ω; simp [ar1BenchmarkProcess]
  rw [heq]; exact (StronglyMeasurable.tsum fun j : ℕ ↦ (measurable_const.mul
    (meas_coord_stdGauss (hk j))).stronglyMeasurable (mα := mS)).measurable
private lemma ae_ar1BenchmarkProcess_rec (i : ℤ) :
    ∀ᵐ ω ∂stdGaussProd,
      ar1BenchmarkProcess i ω = ω i + (1 / 2 : ℝ) * ar1BenchmarkProcess (i - 1) ω := by
  have hbound (r : ℤ) : eLpNorm (fun ω : ℤ → ℝ ↦ ω r) 2 stdGaussProd ≤ ENNReal.ofReal 1 := by
    set x : ℝ := (eLpNorm (fun ω : ℤ → ℝ ↦ ω r) 2 stdGaussProd).toReal
    have hx : 0 ≤ x := ENNReal.toReal_nonneg
    have h2 := (integral_rpow_eq_eLpNorm_toReal_rpow two_pos
      (show MemLp (fun ω : ℤ → ℝ ↦ ω r) (ENNReal.ofReal 2) stdGaussProd by
        simpa using memLp_eval_stdGauss r 2 (by simp))).2
    simp only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, Real.rpow_two, sq_abs,
      integral_sq_eval_stdGauss r] at h2
    rw [← ENNReal.ofReal_toReal (memLp_eval_stdGauss r 2 (by simp)).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (by nlinarith : x ≤ 1)
  filter_upwards [ae_summable_abs_mul_lag_of_eLpNorm_le one_le_two ENNReal.ofReal_ne_top
    summable_abs_half_pow (fun r ↦ (measurable_pi_apply r).aestronglyMeasurable) hbound i]
    with ω hω
  have hsp := hω.of_abs.sum_add_tsum_nat_add 1
  simp only [ar1BenchmarkProcess, causalProcess_apply, ar1BenchmarkFunctional_apply,
    causalLinearFunctional_apply, zero_add]
  rw [← hsp, Finset.sum_range_one, pow_zero, one_mul, Nat.cast_zero, sub_zero]
  congr 1; rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
  rw [pow_add, pow_one, mul_comm ((1 / 2 : ℝ) ^ j) (1 / 2), mul_assoc]; congr 2; push_cast; ring
private lemma memLp_sq_two_of_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) :
    MemLp (fun ω ↦ (f ω) ^ 2) 2 P ∧
      (eLpNorm (fun ω ↦ (f ω) ^ 2) 2 P).toReal ≤ (eLpNorm f 4 P).toReal ^ 2 := by
  have h4 : ENNReal.ofReal (2 * 2) = (4 : ℝ≥0∞) := by norm_num
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hp := eLpNorm_mul_half_le (by norm_num : (0 : ℝ) < 2 * 2) (h4.symm ▸ hf) (h4.symm ▸ hf)
  simp only [show 2 * 2 / (2 : ℝ) = 2 by norm_num] at hp
  have hae : (fun ω ↦ f ω * f ω) =ᵐ[P] fun ω ↦ (f ω) ^ 2 :=
    Eventually.of_forall fun ω ↦ (sq (f ω)).symm
  refine ⟨(h2 ▸ hp.1).ae_eq hae, ?_⟩
  rw [← eLpNorm_congr_ae hae, ← h2, ← h4]; exact hp.2.trans_eq (sq _).symm
private lemma memLp_ar1Benchmark_exp (q : ℝ≥0∞) (hq : q ≤ 20) (i : ℤ) :
    MemLp (ar1BenchmarkProcess i) q stdGaussProd := by
  obtain ⟨_, _, _, _, hmem20, _, _, _, _⟩ :=
    isMediumRangeDependent_iff.mp
      (isShortRangeDependentScalar_iff.mp isShortRangeDependentScalar_ar1BenchmarkFunctional)
  exact (hmem20 0 i ()).mono_exponent (hq.trans (by norm_num : (20 : ℝ≥0∞) ≤ ENNReal.ofReal 20))
private noncomputable def ar1MartingaleDiff (c₁ c₂ : ℝ) (i : ℤ) (ω : ℤ → ℝ) : ℝ :=
  c₁ * ((ω i) ^ 2 - 1) + c₂ * (ω i * ar1BenchmarkProcess (i - 1) ω)
private lemma measurable_blockSigma_ar1MartingaleDiff (c₁ c₂ : ℝ) {i₁ i₂ : ℤ} (h : i₁ < i₂) :
    Measurable[TauCeti.Probability.blockSigma (fun r (x : ℤ → ℝ) ↦ x r) (Set.Iio i₂)]
      (ar1MartingaleDiff c₁ c₂ i₁) :=
  (measurable_const.mul (((meas_coord_stdGauss (Set.mem_Iio.mpr h)).pow_const 2).sub
    measurable_const)).add (measurable_const.mul ((meas_coord_stdGauss (Set.mem_Iio.mpr h)).mul
      (measurable_blockSigma_ar1BenchmarkProcess fun j ↦ Set.mem_Iio.mpr (by omega))))
private lemma memLp_four_sq_sub_one_stdGauss (i : ℤ) :
    MemLp (fun ω : ℤ → ℝ ↦ (ω i) ^ 2 - 1) 4 stdGaussProd := by
  have he8 := memLp_eval_stdGauss i (ENNReal.ofReal (2 * 4)) ENNReal.ofReal_ne_top
  have h4 : ENNReal.ofReal 4 = (4 : ℝ≥0∞) := by norm_num
  have hp := eLpNorm_mul_half_le (by norm_num : (0 : ℝ) < 2 * 4) he8 he8
  simp only [show 2 * 4 / (2 : ℝ) = 4 by norm_num] at hp
  have hsq : MemLp (fun ω : ℤ → ℝ ↦ (ω i) ^ 2) 4 stdGaussProd :=
    (h4 ▸ hp.1).ae_eq (Eventually.of_forall fun ω ↦ (sq (ω i)).symm)
  exact hsq.sub (memLp_const (1 : ℝ))
private lemma memLp_four_ar1MartingaleDiff (c₁ c₂ : ℝ) (i : ℤ) :
    MemLp (ar1MartingaleDiff c₁ c₂ i) 4 stdGaussProd := by
  have he8 := memLp_eval_stdGauss i (ENNReal.ofReal (2 * 4)) ENNReal.ofReal_ne_top
  have h8 : ENNReal.ofReal (2 * 4) = (8 : ℝ≥0∞) := by norm_num
  have h4 : ENNReal.ofReal 4 = (4 : ℝ≥0∞) := by norm_num
  have hp := eLpNorm_mul_half_le (by norm_num : (0 : ℝ) < 2 * 4)
    he8 (h8.symm ▸ memLp_ar1Benchmark_exp 8 (by norm_num) (i - 1))
  simp only [show 2 * 4 / (2 : ℝ) = 4 by norm_num] at hp
  exact ((memLp_four_sq_sub_one_stdGauss i).const_mul c₁).add ((h4 ▸ hp.1).const_mul c₂)
private lemma integral_ar1MartingaleDiff_mul_of_lt (c₁ c₂ : ℝ) {i₁ i₂ : ℤ} (hlt : i₁ < i₂) :
    ∫ ω, ar1MartingaleDiff c₁ c₂ i₁ ω * ar1MartingaleDiff c₁ c₂ i₂ ω ∂stdGaussProd = 0 := by
  set f₁ : (ℤ → ℝ) → ℝ := fun ω ↦ c₁ * ar1MartingaleDiff c₁ c₂ i₁ ω
  set f₂ : (ℤ → ℝ) → ℝ :=
    fun ω ↦ c₂ * ar1MartingaleDiff c₁ c₂ i₁ ω * ar1BenchmarkProcess (i₂ - 1) ω
  have hmeas_d₁ := measurable_blockSigma_ar1MartingaleDiff c₁ c₂ hlt
  have hmeas_f₁ : Measurable[TauCeti.Probability.blockSigma (fun r (x : ℤ → ℝ) ↦ x r)
      (Set.Iio i₂)] f₁ := measurable_const.mul hmeas_d₁
  have hmeas_f₂ : Measurable[TauCeti.Probability.blockSigma (fun r (x : ℤ → ℝ) ↦ x r)
      (Set.Iio i₂)] f₂ := (measurable_const.mul hmeas_d₁).mul
    (measurable_blockSigma_ar1BenchmarkProcess fun j ↦ Set.mem_Iio.mpr (by omega))
  have hmem_sq : MemLp (fun ω : ℤ → ℝ ↦ (ω i₂) ^ 2 - 1) 2 stdGaussProd :=
    (memLp_four_sq_sub_one_stdGauss i₂).mono_exponent (by norm_num)
  have hmem_f₂ : MemLp f₂ 2 stdGaussProd := by
    have h4 : ENNReal.ofReal (2 * 2) = (4 : ℝ≥0∞) := by norm_num
    have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    have hp := eLpNorm_mul_half_le (by norm_num : (0 : ℝ) < 2 * 2)
      (h4.symm ▸ ((memLp_four_ar1MartingaleDiff c₁ c₂ i₁).const_mul c₂))
      (h4.symm ▸ memLp_ar1Benchmark_exp 4 (by norm_num) (i₂ - 1))
    simp only [show 2 * 2 / (2 : ℝ) = 2 by norm_num] at hp; exact h2 ▸ hp.1
  rw [show (fun ω ↦ ar1MartingaleDiff c₁ c₂ i₁ ω * ar1MartingaleDiff c₁ c₂ i₂ ω) =
      fun ω ↦ ((ω i₂) ^ 2 - 1) * f₁ ω + ω i₂ * f₂ ω by
        ext ω; simp only [ar1MartingaleDiff, f₁, f₂]; ring,
    integral_add (f := fun ω ↦ ((ω i₂) ^ 2 - 1) * f₁ ω) (g := fun ω ↦ ω i₂ * f₂ ω)
      (hmem_sq.integrable_mul
        (((memLp_four_ar1MartingaleDiff c₁ c₂ i₁).mono_exponent (p := 2) (by norm_num)).const_mul
          c₁))
      ((memLp_eval_stdGauss i₂ 2 (by simp)).integrable_mul hmem_f₂),
    integral_comp_eval_mul_block i₂ (g := fun x ↦ x ^ 2 - 1)
      ((measurable_id.pow_const 2).sub measurable_const) hmeas_f₁,
    integral_sub (f := fun ω : ℤ → ℝ ↦ (ω i₂) ^ 2) (g := fun _ ↦ (1 : ℝ))
      ((memLp_eval_stdGauss i₂ 2 (by simp)).integrable_sq) (integrable_const 1),
    integral_sq_eval_stdGauss i₂, integral_const, probReal_univ, one_smul, sub_self, zero_mul,
    integral_comp_eval_mul_block i₂ (g := fun x ↦ x) measurable_id hmeas_f₂,
    integral_eval_stdGauss i₂, zero_mul, add_zero]
private lemma integral_ar1MartingaleDiff_sq (c₁ c₂ : ℝ) (i : ℤ) :
    ∫ ω, (ar1MartingaleDiff c₁ c₂ i ω) ^ 2 ∂stdGaussProd = 2 * c₁ ^ 2 + (4 / 3) * c₂ ^ 2 := by
  have hmeas_X := measurable_blockSigma_ar1BenchmarkProcess (S := Set.Iio i)
    (k := i - 1) fun j ↦ Set.mem_Iio.mpr (by omega)
  have he_sq2 := (memLp_sq_two_of_four (memLp_eval_stdGauss i 4 (by simp))).1
  have hint_e4 : Integrable (fun ω : ℤ → ℝ ↦ (ω i) ^ 4) stdGaussProd :=
    (he_sq2.integrable_mul he_sq2).congr (Eventually.of_forall fun ω ↦ by simp; ring)
  have hint_sq1 : Integrable (fun ω : ℤ → ℝ ↦ ((ω i) ^ 2 - 1) ^ 2) stdGaussProd :=
    (memLp_sq_two_of_four (memLp_four_sq_sub_one_stdGauss i)).1.integrable one_le_two
  have hint_2e2 : Integrable (fun ω : ℤ → ℝ ↦ 2 * (ω i) ^ 2) stdGaussProd :=
    ((memLp_eval_stdGauss i 2 (by simp)).integrable_sq).const_mul 2
  have hval₁ : ∫ ω, ((ω i) ^ 2 - 1) ^ 2 ∂stdGaussProd = 2 := by
    rw [show (fun ω : ℤ → ℝ ↦ ((ω i) ^ 2 - 1) ^ 2) = fun ω ↦ ((ω i) ^ 4 - 2 * (ω i) ^ 2) + 1 by
        ext ω; ring,
      integral_add (f := fun ω : ℤ → ℝ ↦ (ω i) ^ 4 - 2 * (ω i) ^ 2) (g := fun _ ↦ (1 : ℝ))
        (hint_e4.sub hint_2e2) (integrable_const 1),
      integral_sub (f := fun ω : ℤ → ℝ ↦ (ω i) ^ 4) (g := fun ω ↦ 2 * (ω i) ^ 2) hint_e4 hint_2e2,
      integral_const_mul, integral_pow_four_eval_stdGauss i, integral_sq_eval_stdGauss i,
      integral_const, probReal_univ, one_smul]; norm_num
  have hmem_cub : MemLp (fun ω : ℤ → ℝ ↦ ((ω i) ^ 2 - 1) * ω i) 2 stdGaussProd := by
    have h4 : ENNReal.ofReal (2 * 2) = (4 : ℝ≥0∞) := by norm_num
    have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    have hp := eLpNorm_mul_half_le (by norm_num : (0 : ℝ) < 2 * 2)
      (h4.symm ▸ memLp_four_sq_sub_one_stdGauss i) (memLp_eval_stdGauss i _ ENNReal.ofReal_ne_top)
    simp only [show 2 * 2 / (2 : ℝ) = 2 by norm_num] at hp; exact h2 ▸ hp.1
  have hint_cross := hmem_cub.integrable_mul (memLp_ar1Benchmark_exp 2 (by norm_num) (i - 1))
  have hval₂ : ∫ ω, (((ω i) ^ 2 - 1) * ω i) * ar1BenchmarkProcess (i - 1) ω ∂stdGaussProd = 0 := by
    rw [integral_comp_eval_mul_block i (g := fun x ↦ (x ^ 2 - 1) * x)
      (((measurable_id.pow_const 2).sub measurable_const).mul measurable_id) hmeas_X,
      integral_ar1Benchmark_eq_zero (i - 1), mul_zero]
  have hint_prod := he_sq2.integrable_mul
    (memLp_sq_two_of_four (memLp_ar1Benchmark_exp 4 (by norm_num) (i - 1))).1
  have hval₃ : ∫ ω, (ω i) ^ 2 * (ar1BenchmarkProcess (i - 1) ω) ^ 2 ∂stdGaussProd = 4 / 3 := by
    rw [integral_comp_eval_mul_block i (g := fun x ↦ x ^ 2) (measurable_id.pow_const 2)
      (hmeas_X.pow_const 2), integral_sq_eval_stdGauss i, one_mul,
      show (fun ω ↦ (ar1BenchmarkProcess (i - 1) ω) ^ 2) =
        fun ω ↦ ar1BenchmarkProcess (i - 1) ω * ar1BenchmarkProcess (i - 1 - 0) ω by
        ext ω; rw [sub_zero, sq]]
    exact (autocovariance_eq_integral_mul_of_integral_zero isWeaklyStationary_ar1Benchmark
      (integral_ar1Benchmark_eq_zero 0) (i - 1) 0).trans autocovariance_ar1Benchmark_zero
  let g₁ : (ℤ → ℝ) → ℝ := fun ω ↦ c₁ ^ 2 * ((ω i) ^ 2 - 1) ^ 2
  let g₂ : (ℤ → ℝ) → ℝ :=
    fun ω ↦ (2 * c₁ * c₂) * ((((ω i) ^ 2 - 1) * ω i) * ar1BenchmarkProcess (i - 1) ω)
  let g₃ : (ℤ → ℝ) → ℝ := fun ω ↦ c₂ ^ 2 * ((ω i) ^ 2 * (ar1BenchmarkProcess (i - 1) ω) ^ 2)
  rw [show (fun ω ↦ (ar1MartingaleDiff c₁ c₂ i ω) ^ 2) = fun ω ↦ (g₁ ω + g₂ ω) + g₃ ω by
        ext ω; simp only [ar1MartingaleDiff, g₁, g₂, g₃]; ring,
    integral_add (f := fun ω ↦ g₁ ω + g₂ ω) (g := g₃)
      ((hint_sq1.const_mul _).add (hint_cross.const_mul _)) (hint_prod.const_mul _),
    integral_add (f := g₁) (g := g₂) (hint_sq1.const_mul _) (hint_cross.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hval₁, hval₂, hval₃]; ring
private lemma eLpNorm_two_toReal_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    (eLpNorm (u + v) 2 P).toReal ≤ (eLpNorm u 2 P).toReal + (eLpNorm v 2 P).toReal :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)).trans_eq (ENNReal.toReal_add hu.eLpNorm_ne_top hv.eLpNorm_ne_top)
private lemma tendsto_eLpNorm_telescoping_martingale_diff
    {Z : ℤ → (ℤ → ℝ) → ℝ} {a b c₁ c₂ : ℝ} (ha : 0 < a)
    (hrec : ∀ i : ℤ, ∀ᵐ ω ∂stdGaussProd,
      a * Z i ω = ar1MartingaleDiff c₁ c₂ i ω +
        b * ((ar1BenchmarkProcess (i - 1) ω) ^ 2 - (ar1BenchmarkProcess i ω) ^ 2)) :
    Tendsto (fun T : ℕ ↦
      (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i ω)
        2 stdGaussProd).toReal)
      atTop (𝓝 (a⁻¹ * Real.sqrt (2 * c₁ ^ 2 + (4 / 3) * c₂ ^ 2))) := by
  let M (T : ℕ) (ω : ℤ → ℝ) : ℝ :=
    (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), ar1MartingaleDiff c₁ c₂ i ω
  let R (T : ℕ) (ω : ℤ → ℝ) : ℝ :=
    ((Real.sqrt (T : ℝ))⁻¹ * b) *
      ((ar1BenchmarkProcess 0 ω) ^ 2 - (ar1BenchmarkProcess (T : ℤ) ω) ^ 2)
  obtain ⟨_, _, _, _, hmem20, _, hB20, _, _⟩ :=
    isMediumRangeDependent_iff.mp
      (isShortRangeDependentScalar_iff.mp isShortRangeDependentScalar_ar1BenchmarkFunctional)
  obtain ⟨B, _, hB⟩ := hB20 0
  have hXsq (t : ℤ) : MemLp (fun ω ↦ (ar1BenchmarkProcess t ω) ^ 2) 2 stdGaussProd ∧
      (eLpNorm (fun ω ↦ (ar1BenchmarkProcess t ω) ^ 2) 2 stdGaussProd).toReal ≤ B ^ 2 := by
    have h4 : MemLp (ar1BenchmarkProcess t) 4 stdGaussProd :=
      memLp_ar1Benchmark_exp 4 (by norm_num) t
    have hle : (eLpNorm (ar1BenchmarkProcess t) 4 stdGaussProd).toReal ≤ B :=
      (ENNReal.toReal_mono (hmem20 0 t ()).eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (4 : ℝ≥0∞) ≤ ENNReal.ofReal 20))).trans
        (hB t ())
    exact ⟨(memLp_sq_two_of_four h4).1,
      (memLp_sq_two_of_four h4).2.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2)⟩
  have hM_mem (T : ℕ) : MemLp (M T) 2 stdGaussProd := by
    rw [show M T = (Real.sqrt (T : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
      ar1MartingaleDiff c₁ c₂ i by ext ω; simp [M, Finset.sum_apply, smul_eq_mul]]
    exact (memLp_finsetSum' _ fun i _ ↦
      (memLp_four_ar1MartingaleDiff c₁ c₂ i).mono_exponent (p := 2) (by norm_num)).const_smul _
  have hR_mem (T : ℕ) : MemLp (R T) 2 stdGaussProd ∧
      (eLpNorm (R T) 2 stdGaussProd).toReal ≤ (Real.sqrt (T : ℝ))⁻¹ * (|b| * (2 * B ^ 2)) := by
    set D : (ℤ → ℝ) → ℝ :=
      fun ω ↦ (ar1BenchmarkProcess 0 ω) ^ 2 - (ar1BenchmarkProcess (T : ℤ) ω) ^ 2
    have hD_le : (eLpNorm D 2 stdGaussProd).toReal ≤ 2 * B ^ 2 := by
      have h := eLpNorm_two_toReal_add_le (hXsq 0).1 (hXsq (T : ℤ)).1.neg; rw [eLpNorm_neg] at h
      rw [show D = (fun ω ↦ (ar1BenchmarkProcess 0 ω) ^ 2) +
        -(fun ω ↦ (ar1BenchmarkProcess (T : ℤ) ω) ^ 2) from rfl]
      linarith [(hXsq 0).2, (hXsq (T : ℤ)).2]
    refine ⟨((hXsq 0).1.sub (hXsq (T : ℤ)).1).const_mul ((Real.sqrt (T : ℝ))⁻¹ * b), ?_⟩
    rw [show R T = ((Real.sqrt (T : ℝ))⁻¹ * b) • D from rfl, eLpNorm_const_smul, ENNReal.toReal_mul,
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD_le (abs_nonneg b))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hM_norm {T : ℕ} (hT : 1 ≤ T) :
      (eLpNorm (M T) 2 stdGaussProd).toReal = Real.sqrt (2 * c₁ ^ 2 + (4 / 3) * c₂ ^ 2) := by
    rw [← sqrt_normalizedSumCovMatrix_diag_eq_eLpNorm stdGaussProd
      (Z := fun i (_ : Unit) ↦ ar1MartingaleDiff c₁ c₂ i) hT ()
      (fun i _ ↦ (memLp_four_ar1MartingaleDiff c₁ c₂ i).mono_exponent (p := 2) (by norm_num)),
      normalizedSumCovMatrix_apply]
    have horth {i₁ i₂ : ℤ} (hne : i₁ ≠ i₂) :
        ∫ ω, ar1MartingaleDiff c₁ c₂ i₁ ω * ar1MartingaleDiff c₁ c₂ i₂ ω ∂stdGaussProd = 0 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact integral_ar1MartingaleDiff_mul_of_lt c₁ c₂ h
      · rw [integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)]
        exact integral_ar1MartingaleDiff_mul_of_lt c₁ c₂ h
    have hsum_eq : ∑ i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), ∑ i₂ ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        ∫ ω, ar1MartingaleDiff c₁ c₂ i₁ ω * ar1MartingaleDiff c₁ c₂ i₂ ω ∂stdGaussProd =
        (T : ℝ) * (2 * c₁ ^ 2 + (4 / 3) * c₂ ^ 2) := by
      trans ∑ _i₁ ∈ Finset.Icc (1 : ℤ) (T : ℤ), (2 * c₁ ^ 2 + (4 / 3) * c₂ ^ 2)
      · refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
        rw [Finset.sum_eq_single i₁ (fun _ _ hne ↦ horth hne.symm) (fun hnot ↦ (hnot hi₁).elim),
          show (fun ω ↦ ar1MartingaleDiff c₁ c₂ i₁ ω * ar1MartingaleDiff c₁ c₂ i₁ ω) =
            fun ω ↦ (ar1MartingaleDiff c₁ c₂ i₁ ω) ^ 2 by ext ω; ring,
          integral_ar1MartingaleDiff_sq]
      · rw [Finset.sum_const, Int.card_Icc, show (T : ℤ) + 1 - 1 = (T : ℤ) by ring,
          Int.toNat_natCast, nsmul_eq_mul]
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    rw [hsum_eq, inv_mul_cancel_left₀ hT_pos.ne']
  have hMR_lim : Tendsto (fun T : ℕ ↦ (eLpNorm (M T + R T) 2 stdGaussProd).toReal) atTop
      (𝓝 (Real.sqrt (2 * c₁ ^ 2 + (4 / 3) * c₂ ^ 2))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hr_zero : Tendsto (fun T : ℕ ↦ (Real.sqrt (T : ℝ))⁻¹ * (|b| * (2 * B ^ 2)))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).mul_const (|b| * (2 * B ^ 2))).congr fun T ↦ by
          simp only [Function.comp_def]; rw [Real.rpow_neg (Nat.cast_nonneg T), Real.sqrt_eq_rpow]
    filter_upwards [eventually_ge_atTop 1, hr_zero.eventually (gt_mem_nhds hε)] with T hT1 hTε
    rw [Real.dist_eq, ← hM_norm hT1]
    have h1 := eLpNorm_two_toReal_add_le (hM_mem T) (hR_mem T).1
    have h2 := eLpNorm_two_toReal_add_le ((hM_mem T).add (hR_mem T).1) (hR_mem T).1.neg
    rw [add_neg_cancel_right, eLpNorm_neg] at h2
    exact (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩).trans_lt ((hR_mem T).2.trans_lt hTε)
  refine (hMR_lim.const_mul a⁻¹).congr' (Eventually.of_forall fun T ↦ ?_)
  have hae : (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i ω)
      =ᵐ[stdGaussProd] a⁻¹ • (M T + R T) := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.Icc (1 : ℤ) (T : ℤ)))).mpr
      fun i _ ↦ hrec i] with ω hω
    have hbij : ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          ((ar1BenchmarkProcess (i - 1) ω) ^ 2 - (ar1BenchmarkProcess i ω) ^ 2) =
        ∑ r ∈ Finset.range T,
          ((ar1BenchmarkProcess (r : ℤ) ω) ^ 2 - (ar1BenchmarkProcess ((r + 1 : ℕ) : ℤ) ω) ^ 2) :=
      (Finset.sum_bij (fun (r : ℕ) _ ↦ (r : ℤ) + 1)
        (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ⟨(i - 1).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
          by rw [Finset.mem_Icc] at hi; omega⟩)
        (fun r _ ↦ by rw [add_sub_cancel_right, Nat.cast_add, Nat.cast_one])).symm
    have htel := hbij.trans
      (Finset.sum_range_sub' (fun r : ℕ ↦ (ar1BenchmarkProcess (r : ℤ) ω) ^ 2) T)
    rw [Nat.cast_zero] at htel
    have hsum : a * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i ω =
        (∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), ar1MartingaleDiff c₁ c₂ i ω) +
          b * ((ar1BenchmarkProcess 0 ω) ^ 2 - (ar1BenchmarkProcess (T : ℤ) ω) ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i hi ↦ hω i hi, Finset.sum_add_distrib,
        ← Finset.mul_sum, htel]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, M, R]
    calc (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i ω
        = a⁻¹ * ((Real.sqrt (T : ℝ))⁻¹ * (a * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i ω)) := by
            field_simp [ha.ne']
      _ = a⁻¹ * ((Real.sqrt (T : ℝ))⁻¹ *
            ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), ar1MartingaleDiff c₁ c₂ i ω +
            (Real.sqrt (T : ℝ))⁻¹ * b *
              ((ar1BenchmarkProcess 0 ω) ^ 2 - (ar1BenchmarkProcess (T : ℤ) ω) ^ 2)) := by
            rw [hsum]; ring
  symm; dsimp only; rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, ENNReal.toReal_mul,
    Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr ha),
    ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le)]
private lemma eventually_var_of_telescoping {Z : ℤ → (ℤ → ℝ) → ℝ} {a b c₁ c₂ : ℝ} (ha : 0 < a)
    (hlim_gt : (a / 2) ^ 2 < 2 * c₁ ^ 2 + (4 / 3) * c₂ ^ 2)
    (hrec : ∀ i : ℤ, ∀ᵐ ω ∂stdGaussProd,
      a * Z i ω = ar1MartingaleDiff c₁ c₂ i ω +
        b * ((ar1BenchmarkProcess (i - 1) ω) ^ 2 - (ar1BenchmarkProcess i ω) ^ 2)) :
    ∀ᶠ T : ℕ in atTop, (1 / 2 : ℝ) <
      (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i ω)
        2 stdGaussProd).toReal := by
  have hgt : (1 / 2 : ℝ) < a⁻¹ * Real.sqrt (2 * c₁ ^ 2 + (4 / 3) * c₂ ^ 2) := by
    rw [show (1 / 2 : ℝ) = a⁻¹ * (a / 2) by field_simp [ha.ne']]
    exact mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt hlim_gt) (inv_pos.mpr ha)
  exact (tendsto_eLpNorm_telescoping_martingale_diff ha hrec).eventually (lt_mem_nhds hgt)

/-- Asymptotic $L^2$ partial-sum variance lower bound (`> 1 / 2` eventually in `T`) for
`autocovCenteredLag` on the Gaussian AR(1) benchmark at lags `j ≤ 1`. -/
theorem eventually_var_autocovCenteredLag_ar1Benchmark :
    ∀ᶠ T : ℕ in atTop, ∀ j ≤ 1, (1 / 2 : ℝ) <
      (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          autocovCenteredLag (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r)
            (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) i j ω)
        2 (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1)).toReal := by
  have h0 := eventually_var_of_telescoping
    (Z := fun i ω ↦ autocovCenteredLag (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r)
      stdGaussProd i 0 ω)
    (a := 3 / 4) (b := 1 / 4) (c₁ := 1) (c₂ := 1) (by norm_num) (by norm_num) fun i ↦ by
      filter_upwards [ae_ar1BenchmarkProcess_rec i] with ω hω
      rw [autocovCenteredLag_apply, Nat.cast_zero, sub_zero, autocovariance_ar1Benchmark_zero,
        ar1MartingaleDiff]
      change (3 / 4 : ℝ) * (ar1BenchmarkProcess i ω * ar1BenchmarkProcess i ω - 4 / 3) = _
      rw [hω]; ring
  have h1 := eventually_var_of_telescoping
    (Z := fun i ω ↦ autocovCenteredLag (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r)
      stdGaussProd i 1 ω)
    (a := 3 / 4) (b := 1 / 2) (c₁ := 1 / 2) (c₂ := 5 / 4) (by norm_num) (by norm_num) fun i ↦ by
      filter_upwards [ae_ar1BenchmarkProcess_rec i] with ω hω
      rw [autocovCenteredLag_apply, Nat.cast_one, autocovariance_ar1Benchmark_one,
        ar1MartingaleDiff]
      change (3 / 4 : ℝ) * (ar1BenchmarkProcess i ω * ar1BenchmarkProcess (i - 1) ω - 2 / 3) = _
      rw [hω]; ring
  filter_upwards [h0, h1] with T hT0 hT1 j hj
  interval_cases j
  · exact hT0
  · exact hT1

/-- Asymptotic $L^2$ partial-sum variance lower bound (`> 1 / 2` eventually in `T`) for
`autocorrInfluence` at lag `1` on the Gaussian AR(1) benchmark. -/
theorem eventually_var_autocorrInfluence_ar1Benchmark :
    ∀ᶠ T : ℕ in atTop, (1 / 2 : ℝ) <
      (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          autocorrInfluence (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r)
            (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) i 1 ω)
        2 (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1)).toReal :=
  eventually_var_of_telescoping
    (Z := fun i ω ↦ autocorrInfluence (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r)
      stdGaussProd i 1 ω)
    (a := 1) (b := 3 / 8) (c₁ := 0) (c₂ := 3 / 4) one_pos (by norm_num) fun i ↦ by
      filter_upwards [ae_ar1BenchmarkProcess_rec i] with ω hω
      rw [autocorrInfluence_apply, Nat.cast_one, autocovariance_ar1Benchmark_zero,
        autocovariance_ar1Benchmark_one, ar1MartingaleDiff]
      change (1 : ℝ) * (-(2 / 3 / (4 / 3 : ℝ) ^ 2) * ((ar1BenchmarkProcess i ω) ^ 2 - 4 / 3) +
        (1 / (4 / 3 : ℝ)) * (ar1BenchmarkProcess i ω * ar1BenchmarkProcess (i - 1) ω - 2 / 3)) = _
      rw [hω]; ring

private lemma arInfluence_ar1Benchmark_eq_autocorrInfluence (i : ℤ) (j : Fin 1) (ω : ℤ → ℝ) :
    arInfluence (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r) stdGaussProd 1 i j ω =
      autocorrInfluence (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r)
        stdGaussProd i 1 ω := by
  fin_cases j
  set σ : ℕ → ℝ := fun l ↦ autocovariance (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r)
    stdGaussProd (l : ℤ)
  have hσ0 : σ 0 = 4 / 3 := autocovariance_ar1Benchmark_zero
  have hσ1 : σ 1 = 2 / 3 := autocovariance_ar1Benchmark_one
  set A := toeplitzCovMatrix 1 σ
  have hA00 : A 0 0 = 4 / 3 := by simp [A, hσ0]
  have hdet : IsUnit A.det := by
    rw [Matrix.det_fin_one, hA00]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hinv00 : A⁻¹ 0 0 = 3 / 4 := by
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv A hdet) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, hA00, Matrix.one_apply_eq] at hmul; linarith
  have hγ0 : lagCovVec 1 σ 0 = 2 / 3 := by simp [lagCovVec_apply, hσ1]
  have hb0 : arLinearizationCol 1 A⁻¹ (lagCovVec 1 σ) 0 0 = -(3 / 8 : ℝ) := by
    simp only [arLinearizationCol_zero, Pi.neg_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.mul_apply, hinv00, hγ0]; norm_num
  have hb1 : arLinearizationCol 1 A⁻¹ (lagCovVec 1 σ) 1 0 = (3 / 4 : ℝ) := by
    have hlast := congrFun (arLinearizationCol_last (le_refl 1) A⁻¹ (lagCovVec 1 σ)) 0
    rw [show Fin.last 1 = (1 : Fin 2) from rfl,
      show (⟨1 - 1, _⟩ : Fin 1) = (0 : Fin 1) from rfl] at hlast
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.single_eq_same,
      mul_one, hinv00] using hlast
  rw [arInfluence_apply, Fin.sum_univ_two, autocorrInfluence_apply]
  change arLinearizationCol 1 A⁻¹ (lagCovVec 1 σ) 0 0 *
      (ar1BenchmarkProcess i ω * ar1BenchmarkProcess (i - 0) ω - σ 0) +
    arLinearizationCol 1 A⁻¹ (lagCovVec 1 σ) 1 0 *
      (ar1BenchmarkProcess i ω * ar1BenchmarkProcess (i - 1) ω - σ 1) =
    -(σ 1 / (σ 0) ^ 2) * ((ar1BenchmarkProcess i ω) ^ 2 - σ 0) +
      (1 / σ 0) * (ar1BenchmarkProcess i ω * ar1BenchmarkProcess (i - 1) ω - σ 1)
  rw [hb0, hb1, hσ0, hσ1, sub_zero]; ring

/-- Asymptotic $L^2$ partial-sum variance lower bound (`> 1 / 2` eventually in `T`) for
`arInfluence` at order `p = 1` on the Gaussian AR(1) benchmark. -/
theorem eventually_var_arInfluence_ar1Benchmark :
    ∀ᶠ T : ℕ in atTop, ∀ j : Fin 1, (1 / 2 : ℝ) <
      (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          arInfluence (fun r ↦ causalProcess (ar1BenchmarkFunctional r) r)
            (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1) 1 i j ω)
        2 (Measure.infinitePi fun _ : ℤ ↦ gaussianReal 0 1)).toReal := by
  filter_upwards [eventually_var_autocorrInfluence_ar1Benchmark] with T hT j
  simpa only [arInfluence_ar1Benchmark_eq_autocorrInfluence] using hT

end AR1Benchmark

end Papers.arxiv_2110_14067
